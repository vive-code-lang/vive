-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Slices
import Vive.Compiler.FrameFacts
import Vive.Compiler.ProviderFacts
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Source.Module.Files
import Vive.Surface.Driver.TemplateFacts

/-! Caller-visible facts for reviewing an entire standard module, including
    the declarations and implementations supplied by its import closure. -/
namespace Vive.Compiler.Package.SourceContract
open Core Lean

private structure View where
  declarations : Declarations.RequirementView
  members : Std.HashMap String Member
  selections : Declarations.MethodSelections
  restrictions : CallPolicies (Std.HashSet String)

/-- Equal source names in distinct files can carry separate obligations. -/
private def reference (d : Proc) :=
  d.linkageOrigin.getD d.origin ++ "::" ++ d.sourceName

private def View.applications (v : View) (name : String) :=
  (v.declarations.applications name v.selections).filter fun app => (v.declarations.methods.lookup app.name).isSome

private def View.requirements (v : View) (m : Member) (offer : LinkedWorker) (name : String)
    (source? : Option Proc := none) : List (String × Json) :=
  let rename := fun n => if n == m.signature.name then name else
    (v.declarations.procedures[n]?).elim n reference
  let exposed := v.declarations.forProcedure m.signature
  let duties := exposed.map fun u =>
    let u := u.rename rename
    if u.selectedBody.isSome then toJson (Declarations.requirement false u) else Promises.requirement u
  let requires := Promises.unique (Promises.needs {m with abi := offer, requirements := []} ++ duties)
  -- A private method can appear as a check of the visible caller. Retain
  -- the actual type tuple that selects one of its implementations.
  let named := Std.HashSet.ofList <| exposed.filterMap fun u => match u.reported with
    | .inr app | .inl (.binding app) => some app
    | _ => none
  let selections := v.applications m.signature.name
  let defaultBody := (v.declarations.methods.lookup m.signature.name).any (·.hasDefault)
  let ordinary := selections.isEmpty && !defaultBody
  let reads := if ordinary || m.abi.withoutDestinations.isEmpty then []
    else v.selections.withoutDestinations m.signature.name
  let inputs := if ordinary && !Declarations.uncoveredInput m.signature m.abi.readOnly then {}
    else v.selections.inputs m.signature.name
  let inputs := if ordinary then {inputs with bankWrites := [], ownerWrites := []} else inputs
  let checks := Core.deferredIndex fun _ =>
    (v.selections.permissions m.signature.name,v.selections.inactive m.signature.name)
  let apps := selections.filterMap fun app => do
    let (duties,inactive) := checks.get
    let dormant := inactive.any (·.contains app)
    let uses := Declarations.applicationRequirements (duties.getD app []) (inputs.forwarded.getD app [])
    guard (dormant || !uses.isEmpty || !named.contains app)
    let row := toJson {app with name := reference v.declarations.procedures[app.name]!}
    let row := if dormant then row.setObjVal! "reachable" (toJson false) else row
    if uses.isEmpty then return row
    return row.setObjVal! "requires" (Promises.unique (uses.map toJson))
  let blocked := if ordinary then [] else Declarations.bodyExcludes v.restrictions m.signature.name
  let guarded := if ordinary then m.workerSafe && !m.abi.isolated && !m.signature.isMethod
    else Declarations.checksResources v.restrictions m.signature.name
  let effects := if guarded && m.abi.resourceFlow.isNone then v.selections.effects m.signature.name else none
  ("requires",requires) :: (if apps.isEmpty then [] else [("applications",Promises.unique apps)]) ++
    (if blocked.isEmpty then [] else [("bodyExcludes",toJson blocked)]) ++
    inputs.writes ++ (if ordinary then [] else
      bodyReads inputs.ownerReads reads (v.selections.conditionalReads m.signature.name)) ++
    Json.opt "bodyEffects" (effects.map fun es => Promises.unique (bodyEffects (source?.getD m.signature) es))

/-- A re-export can expose a specialization without selecting its worker.
    Keep the obligations of each target, naming only public workers. -/
private def View.target (v : View) (caller n : String) : Json :=
  let worker := v.members[n]!
  let d := v.declarations.procedures[n]!
  let m := if v.declarations.frames.contains n then sliceMember d worker else worker
  let name := if d.isPrivate then none else some (reference d)
  Json.mkObj <| Json.opt "definition" name ++ v.requirements worker m.abi caller (some d) ++ [
    ("ensures",toJson (Promises.guarantees m)),
    ("trust",toJson m.abi.grants.mergeSort),("effects",toJson (Promises.effects m)),
    ("readOnly",toJson m.abi.readOnly),("ownerReads",toJson m.abi.ownerReads),("bankWrites",toJson m.abi.byteBankWrites),
    ("defaultFP",toJson m.abi.fp),("clobbersFP",toJson m.abi.clobbersFP)]

private def View.bindings (v : View) (caller : String) (b : ProcedureBindings) : Json :=
  let target := v.target caller
  Json.mkObj [
    ("default",toJson b.hasDefault),
    ("targets",Promises.unique (b.targets.map fun (ts,n) => toJson (ts,target n))),
    ("receivers",Promises.unique (b.receivers.map fun (t,n) => toJson (t,target n))),
    ("families",Promises.unique (b.families.map fun (n,f) => toJson (n,f.params,f.associated,target f.target)))]

private def View.member (v : View) (worker : Member) (h : Option Source.Declaration)
    (slice? : Option Proc := none) : Json :=
  let m := slice?.elim worker (sliceMember · worker)
  let d := m.signature
  let frame := h.bind (·.procedure) |>.map (·.frame)
  let shape := frame.map Promises.sourceShape
  let name := reference d
  let methods := (v.declarations.methods.lookup worker.signature.name).map (v.bindings name)
  let facts := Promises.offer {m with requirements := []} shape
  facts.mergeObj <| Json.mkObj <|
    v.requirements worker m.abi name slice? ++ Json.opt "bindings" methods ++ Json.opt "provider" (providerFacts? d) ++
    Json.opt "arithmetic" (h.bind (·.wordArithmetic)) ++
    Json.opt "flow" m.abi.resourceFlow ++
    [("definition",toJson (d.linkageOrigin.getD d.origin,d.sourceName)),
     ("retained",toJson m.retained.mergeSort),("defaultFP",toJson m.abi.fp),
     ("clobbersFP",toJson m.abi.clobbersFP)]

/-- The representation of a sealed record can affect its uses even when
    its fields are invisible. Reduce each permission to its type parameters. -/
private def View.nominal (v : View) (r : Record) (h : Option Source.Declaration) : Json :=
  let records := v.declarations.records
  let n := Declarations.nominal records none r
  let disposer := r.disposer.map fun s =>
    match StorageProvider.worker? s with
    | none => toJson s
    | some worker => Json.mkObj [("worker",v.target r.name worker),("clobbersFP",toJson (StorageProvider.clobbersFP s))]
  let ty := Ty.named r.name (r.params.map Ty.var)
  let properties : List Requirements.Property := [.duplicate,.forget,.sharedElement,.dispose,.mobile,.key,.order,.cObject]
  let uses := properties.filterMap fun k =>
    (k.parameters records ty).map fun names => (k.name,toJson names.eraseDups.mergeSort)
  let selections := h.toList.flatMap fun d => (Source.RecordMembers.selections d.words).2
  let visible := n.constructible || r.openCases
  let order := if visible then (r.fields.filter (·.isOrderField)).map (·.name) else []
  let payloads := if visible && !r.cases.isEmpty then r.fields.map (·.name) else []
  (toJson {n with disposer := none}).mergeObj <| Json.mkObj <|
    Json.opt "fieldDefaults" (h.bind (·.fieldDefaults?)) ++ Json.opt "emptyValue" r.emptyValue? ++
    Json.opt "disposer" disposer ++
    [("uses",Json.mkObj uses),("order",toJson order),("payloads",toJson payloads),
     ("selections",toJson selections),("vtable",toJson r.vtable)]

/-- A package client sees the published selections of a module. An alias
    and the defining worker can have different names and different owners. -/
private def exports (scope : Surface.Package.Scope) : Source.FileExports :=
  scope.modules.fold (init := {}) fun names _ m =>
    if m.name.isEmpty then names.merge m.exports else names.qualify m.exports m.name

private def dataName? (d : Source.Declaration) : Option String := do
  let words := (Source.recordModifiers d.header.words).2.2
  let words := if words.head? == some "static" then words.tail else words
  let kind :: name :: _ := words | none
  guard (kind != "import" && kind != "frame")
  return Source.Targets.name name

private def rows (names : Source.Symbols) (lookup : String → Option Json) : Json :=
  Json.mkObj (names.toList.filterMap fun (name,symbol) => (lookup symbol).map (name,·))

/-- Numeric tables, including offsets, lower to checked lookup workers.
    Package headers retain at most the schema of these tables. -/
private def cells (m : Member) : Option WordTable := do
  let .step (.lookup _ table) .. ← (← m.body).code[0]? | none
  return table

def describe (a : Admitted) (files : Source.Files) : Result Json := do
  let scope := files.publicCalls.typeScope
  let u := a.product.image
  let visible := exports a.sources.scope
  let layouts ← namedFrames files u.headers visible.nominals
  let mut frames : Std.HashMap String Source.Declaration := {}
  let mut declarations : Std.HashMap String Source.Declaration := {}
  for file in u.headers do
    for d in file.declarations do
      if let some p := d.procedure then
        frames := frames.insert (Source.Targets.name p.name) (layouts.display (file.file.getD "") d)
      else if let some key := dataName? d then
        declarations := declarations.insert key d
  let inputs := childFrames u.slices u.members
  let procs := Analysis.toMap u.members fun m =>
    let d := m.signature
    (d.name,(inputs[d.name]?).elim d fun (source,_) => {source with name := d.name})
  let workers := Analysis.toMap u.slices fun s => (s.source.name,s)
  let ids := visible.procedures.values ++ visible.inherent.values.flatMap (·.values)
  let entries := ids.flatMap fun key => (workers[key]?).elim [key] (·.entries.map Prod.snd)
  let members := Analysis.toMap u.members fun m => (m.signature.name,m)
  let duties : Declarations.RequirementView :=
    ⟨.ofList u.methods,Member.requirementsByName u.members,procs,u.records,none,inputs.map fun _ => Prod.snd⟩
  let checked := a.product.reviewWorkers
  let selections := duties.checkedSelections {methods := u.methods, records := u.records, procs := checked}
    (published? := some fun n => members[n]!.abi.ownerReads)
  let restrictions ← if u.methods.isEmpty then pure ⟨{},{},{}⟩ else do
    let blocked := checked.filter fun q => !members[q.decl.name]!.abi.isolated
    Declarations.bodyRestrictions blocked u.methods u.records
  let view : View := ⟨duties,members,selections,restrictions⟩
  let member : String → Option Json := fun symbol => do
    let m ← view.members[symbol]?
    let h := frames[symbol]?
    guard (!m.signature.isPrivate && !(h.bind (·.emptyValue?)).isSome)
    return view.member m h
  let slice : String → Option Json := fun symbol => do
    let s ← workers[symbol]?
    return Json.mkObj <| s.entries.map fun (key,name) =>
      (key,view.member view.members[name]! frames[symbol]? (some s.source))
  let records := Analysis.toMap u.records fun r => (r.name,r)
  let declaration := fun symbol => declarations[symbol]?.map fun d =>
    Json.mkObj [("header",toJson d.words),("type",toJson d.tableType?),("rows",toJson (d.body.map (·.words)))]
  let typeContract := fun symbol =>
    match records[symbol]? with
    | some r => some (view.nominal r declarations[symbol]?)
    | none => (declaration symbol).map fun schema =>
      (scope.alias? symbol).elim schema fun (_,ty) =>
        schema.setObjVal! "resolved" (toJson (Declarations.typeJson ty))
  let procedures := ids.filterMap fun key => do
    let d ← (workers[key]?.map (·.source)) <|> procs[key]?
    guard (!d.isPrivate)
    return Declarations.procedure key d view.declarations false
  let shapes := u.records.map (Declarations.nominal u.records none)
  let api : Declarations.Interface := ⟨procedures,shapes,[]⟩
  let published := Std.HashSet.ofList visible.nominals.values
  let (templates,roots) ← Surface.Driver.templateFacts files visible.templates
  let (layouts,slots) := layouts.section (ids.filterMap fun k => frames[k]?) roots
  let reachable := api.reachableTypes (published.toList ++ roots ++ Surface.Driver.typeRoots slots) scope
  let required := if u.methods.isEmpty then [] else duties.requiredBindings entries reachable selections
  let bindings := required.map fun (d,b) =>
    let name := reference d
    let choices := view.bindings name b
    (name,if b.hasDefault then choices.setObjVal! "fallback" (view.target name d.name) else choices)
  let reachable := if u.methods.isEmpty then reachable else
    let policies := required.map fun (d,_) => Declarations.procedure d.name d view.declarations false
    let calls := entries ++ required.map (·.1.name)
    let targets := calls.flatMap fun n => (view.declarations.methods.lookup n).elim [] (·.implementations)
    let apps := (calls ++ targets).flatMap view.applications
    let roots := Declarations.typeReferences (apps.flatMap (·.types))
    ({api with procedures := policies} : Declarations.Interface).reachableTypes (roots ++ reachable.toList) scope
  let referenced := reachable.toList.filterMap fun symbol => do
    guard (!published.contains symbol)
    return (symbol,← typeContract symbol)
  let table := fun symbol =>
    let schema := declaration symbol
    match view.members[symbol]?.bind cells with
    | none => schema
    | some data => some ((schema.getD (Json.mkObj [])).setObjVal! "cells" (toJson data))
  let selected := Std.HashSet.ofList visible.tables.values
  let companions := selected.toList.filterMap fun symbol => do
    let d ← declarations[symbol]?
    let ["table",_,_,"offsets",index,_] := d.tableHeader | none
    guard (!selected.contains index)
    return (index,← table index)
  let methods := rows visible.nominals fun symbol =>
    visible.inherent[symbol]?.map fun names => rows names fun worker => member worker <|> slice worker
  return Json.mkObj <| layouts ++ [
    ("procedures",rows visible.procedures member),("slices",rows visible.procedures slice),
    ("types",rows visible.nominals typeContract),("referencedTypes",Json.mkObj referenced),
    ("methods",methods),("templates",templates),
    ("referencedBindings",Json.mkObj bindings),
    ("codes",rows visible.codes declaration),("tables",rows visible.tables table),
    ("referencedTables",Json.mkObj companions),
    ("protocols",Json.mkObj (visible.protocols.toList.map fun (n,siblings) => (n,toJson siblings)))]

end Vive.Compiler.Package.SourceContract
