-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Slices
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Source.Module.Files
import Vive.Surface.Driver.FrameSignature

/-! Caller-visible facts for reviewing an entire standard module, including
    the declarations and implementations supplied by its import closure. -/
namespace Vive.Compiler.Package.SourceContract
open Core Lean

private structure View where
  declarations : Declarations.RequirementView
  members : Std.HashMap String Member

/-- Equal source names in distinct files can carry separate obligations. -/
private def reference (d : Proc) :=
  d.linkageOrigin.getD d.origin ++ "::" ++ d.sourceName

private def View.requirements (v : View) (m : Member) (name : String) : Json :=
  let rename := fun n => if n == m.signature.name then name else
    (v.declarations.procedures[n]?).elim n reference
  let duties := (v.declarations.forProcedure m.signature).map fun u =>
    let u := u.rename rename
    if u.selectedBody.isSome then toJson (Declarations.requirement false u) else Promises.requirement u
  Promises.unique (Promises.needs {m with requirements := []} ++ duties)

/-- A re-export can expose a specialization without selecting its worker.
    Keep the obligations of each target, naming only public workers. -/
private def View.target (v : View) (caller n : String) : Json :=
  let m := v.members[n]!
  let name := if m.signature.isPrivate then none else some (reference m.signature)
  Json.mkObj <| Json.opt "definition" name ++ [
    ("requires",v.requirements m caller),("ensures",toJson (Promises.guarantees m)),
    ("trust",toJson m.abi.grants.mergeSort),("effects",toJson (Promises.effects m)),
    ("readOnly",toJson m.abi.readOnly),("bankWrites",toJson m.abi.byteBankWrites),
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
  let facts := (Promises.offer {m with requirements := []} shape).setObjVal! "requires" (v.requirements worker name)
  let provider := if !d.needsHost then none else some <| Json.mkObj [
    ("leaf",toJson d.nativeLeaf),("mode",toJson d.foreignMode),("call",toJson d.cCall?),
    ("callbackPrefix",toJson d.callbackPrefix),("effect",toJson d.providerEffect)]
  facts.mergeObj <| Json.mkObj <|
    Json.opt "bindings" methods ++ Json.opt "provider" provider ++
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
  guard (kind != "import")
  return Source.Targets.name name

private def rows (names : Source.Symbols) (lookup : String → Option Json) : Json :=
  Json.mkObj (names.toList.filterMap fun (name,symbol) => (lookup symbol).map (name,·))

private def roleFacts (r : Surface.Frame.PlaceTypes) : Json :=
  let named := r.named.toList.map fun (name,ty) =>
    let row := Json.mkObj <| [("type",toJson ty),("edit",toJson (r.editInputs.contains name))] ++
      Json.opt "local" r.forBody.named[name]?
    (name,Surface.Driver.reportOpening row r.inputOpenings[name]?)
  Json.mkObj <| Json.opt "default" r.defaultType ++ [("named",Json.mkObj named)]

/-- Template types can still contain parameters. Follow their bound
    constructors, including aliases inside a reference or an array. -/
private def constructors : TypeExpr → List String
  | .app n args => n :: args.flatMap constructors
  | .array _ t => constructors t
  | .integer _ => []

private def templateFacts (files : Source.Files) (selected : Source.Symbols) : Result (Json × List String) := do
  let wanted := Std.HashSet.ofList selected.values
  let mut facts : Std.HashMap String Json := {}
  let mut types := []
  for (file,names) in files.names do
    let defs := files.families.getD file {}
    let groups := (files.frameImports.getD file {}).ownInputs
    for (name,symbol) in names.own.templates do
      unless wanted.contains symbol do continue
      let some f := defs[name]? <|> groups[name]? | continue
      let mut row := (Surface.Driver.templateSchema f).mergeObj <| Json.mkObj [
        ("name",toJson symbol),("arithmetic",toJson f.arithmetic),("assembly",toJson f.assembly)]
      if let some g := f.inputs? then types := g.val.map (·.ty) ++ types
      unless f.roles.isEmpty do
        let bindings := (files.readerInputs?.map (·.bindings file)).get!
        let roles ← bindings.enter (.family f.arithmetic f.definitionId f.roles) {}
        row := row.setObjVal! "roles" (roleFacts roles)
        types := roles.defaultType.toList ++ roles.named.values ++ types
      facts := facts.insert symbol row
  let roots := (types.filterMap fun t => (TypeExpr.read t).toOption).flatMap constructors
  return (rows selected fun symbol => facts[symbol]?,roots)

/-- Numeric tables, including offsets, lower to checked lookup workers.
    Package headers retain at most the schema of these tables. -/
private def cells (m : Member) : Option WordTable := do
  let .step (.lookup _ table) .. ← (← m.body).code[0]? | none
  return table

def describe (a : Admitted) (files : Source.Files) : Result Json := do
  let scope := files.publicCalls.typeScope
  let u := a.product.image
  let visible := exports a.sources.scope
  let mut frames : Std.HashMap String Source.Declaration := {}
  let mut declarations : Std.HashMap String Source.Declaration := {}
  for file in u.headers do
    for d in file.declarations do
      if let some p := d.procedure then
        frames := frames.insert (Source.Targets.name p.name) d
      else if let some key := dataName? d then
        declarations := declarations.insert key d
  let procs := Analysis.toMap u.members fun m => (m.signature.name,m.signature)
  let view : View := ⟨⟨.ofList u.methods,Member.requirementsByName u.members,procs,u.records,none⟩,
    Analysis.toMap u.members fun m => (m.signature.name,m)⟩
  let member : String → Option Json := fun symbol => do
    let m ← view.members[symbol]?
    let h := frames[symbol]?
    guard (!m.signature.isPrivate && !(h.bind (·.emptyValue?)).isSome)
    return view.member m h
  let workers := Analysis.toMap u.slices fun s => (s.source.name,s)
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
  let ids := visible.procedures.values ++ visible.inherent.values.flatMap (·.values)
  let procedures := ids.filterMap fun key => do
    let d ← (workers[key]?.map (·.source)) <|> procs[key]?
    guard (!d.isPrivate)
    return Declarations.procedure key d view.declarations false
  let shapes := u.records.map (Declarations.nominal u.records none)
  let api : Declarations.Interface := ⟨procedures,shapes,[]⟩
  let published := Std.HashSet.ofList visible.nominals.values
  let (templates,roots) ← templateFacts files visible.templates
  let reachable := api.reachableTypes (published.toList ++ roots) scope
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
  return Json.mkObj [
    ("procedures",rows visible.procedures member),("slices",rows visible.procedures slice),
    ("types",rows visible.nominals typeContract),("referencedTypes",Json.mkObj referenced),
    ("methods",methods),("templates",templates),
    ("codes",rows visible.codes declaration),("tables",rows visible.tables table),
    ("referencedTables",Json.mkObj companions),
    ("protocols",Json.mkObj (visible.protocols.toList.map fun (n,siblings) => (n,toJson siblings)))]

end Vive.Compiler.Package.SourceContract
