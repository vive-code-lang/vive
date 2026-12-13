-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Scope
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Surface.Driver.FrameSignature

/-! Caller-visible facts for reviewing an entire standard module, including
    the declarations and implementations supplied by its import closure. -/
namespace Vive.Compiler.Package.SourceContract
open Core Lean

private structure View where
  declarations : Declarations.RequirementView
  members : Std.HashMap String Member

private def View.requirements (v : View) (m : Member) (name : String) : Json :=
  let rename := fun n => if n == m.signature.name then name else
    (v.declarations.procedures[n]?).elim n Promises.publicName
  let duties := (v.declarations.forProcedure m.signature).map fun u =>
    let u := u.rename rename
    if u.selectedBody.isSome then toJson (Declarations.requirement false u) else Promises.requirement u
  Promises.unique (Promises.needs {m with requirements := []} ++ duties)

/-- A binding can expose a specialization's obligations without exposing
    its private implementation name. -/
private def View.target (v : View) (caller n : String) : Json :=
  let m := v.members[n]!
  if !m.signature.isPrivate then toJson (Promises.publicName m.signature) else
    Json.mkObj [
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

private def View.member (v : View) (m : Member) (d : Proc) (h : Option Source.Declaration) : Json :=
  let frame := h.bind (·.procedure) |>.map (·.frame)
  let shape := frame.bind Promises.logicalShape?
  let roles := frame.map fun f => f.formals.map fun s => (s.name,s.mode)
  let name := Promises.publicName d
  let methods := (v.declarations.methods.lookup m.signature.name).map (v.bindings name)
  let base := {m with signature := d, requirements := []}
  let facts := (Promises.offer base shape).setObjVal! "requires" (v.requirements m name)
  let provider := if !d.needsHost then none else some <| Json.mkObj [
    ("leaf",toJson d.nativeLeaf),("mode",toJson d.foreignMode),("call",toJson d.cCall?),
    ("callbackPrefix",toJson d.callbackPrefix),("effect",toJson d.providerEffect)]
  facts.mergeObj <| Json.mkObj <|
    Json.opt "roles" roles ++ Json.opt "bindings" methods ++ Json.opt "provider" provider ++
    Json.opt "providerMethod" (frame.bind (·.providerMethod?)) ++
    Json.opt "arithmetic" (h.bind (·.wordArithmetic)) ++
    Json.opt "flow" m.abi.resourceFlow ++
    [("retained",toJson m.retained.mergeSort),("defaultFP",toJson m.abi.fp),
     ("clobbersFP",toJson m.abi.clobbersFP)]

/-- Exclusive parameters share slot zero in the worker. Private coordinates
    follow it, then the ordinary parameters in their original order. -/
private def childMember (d : Proc) (m : Member) : Member :=
  let children := (ExclusiveSlices.children d).length
  let leading := m.signature.args.length - (d.args.length - children)
  let positions := fun (xs : List Nat) =>
    (if xs.contains 0 then List.range children else []) ++
    ((xs.filter (· ≥ leading)).map fun i => i - leading + children)
  {m with retained := positions m.retained,
          abi := {m.abi with readOnly := positions m.abi.readOnly, byteBankWrites := positions m.abi.byteBankWrites}}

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

def describe (a : Admitted) : Result Json := do
  let u := a.product.image
  let mut aliases : Surface.Frame.TypeNames := {}
  for (_,m) in a.sources.scope.modules do
    for (n,symbol) in m.nominals do
      if symbol == Surface.Package.memberName m.package m.name n then
        aliases := aliases.insert symbol (m.name ++ "." ++ n)
  let mut frames : Std.HashMap String Source.Declaration := {}
  let mut records : Std.HashMap String Source.Declaration := {}
  let mut vocabulary := []
  for file in u.headers do
    for d in file.declarations do
      if let some p := d.procedure then
        frames := frames.insert (Source.Targets.name p.name) d
      else
        match (Source.recordModifiers d.header.words).2.2 with
        | "record" :: n :: _ | "resource" :: n :: _ | "variant" :: n :: _ =>
          records := records.insert (Source.Targets.name n) d
        | "import" :: _ => continue
        | _ =>
          unless d.isPrivate do
            let d := aliases.declaration d
            vocabulary := Json.mkObj [("header",toJson d.words),("type",toJson d.tableType?),
              ("rows",toJson (d.body.map (·.words)))] :: vocabulary
  let procs := Analysis.toMap u.members fun m => (m.signature.name,m.signature)
  let view : View := ⟨⟨.ofList u.methods,Member.requirementsByName u.members,procs,u.records,none⟩,
    Analysis.toMap u.members fun m => (m.signature.name,m)⟩
  let members := u.members.filterMap fun m => do
    let h := frames[m.signature.name]?
    guard (!m.signature.isPrivate && !(h.bind (·.emptyValue?)).isSome)
    return (Promises.publicName m.signature,view.member m m.signature h)
  let slices := (u.slices.filter (!·.source.isPrivate)).map fun s =>
    let entries := s.entries.map fun (key,name) =>
      (key,view.member (childMember s.source view.members[name]!) s.source frames[s.source.name]?)
    (Promises.publicName s.source,Json.mkObj entries)
  let types := u.records.map fun r => (r.name,view.nominal r records[r.name]?)
  let templates := (← readTemplates a.sources.templates).map fun (key,f) =>
    let schema := Surface.Driver.templateSchema f
    (key,schema.setObjVal! "arithmetic" (toJson f.arithmetic))
  return Json.mkObj [
    ("procedures",Json.mkObj members),("slices",Json.mkObj slices),("types",Json.mkObj types),
    ("templates",Json.mkObj templates),("vocabulary",Promises.unique vocabulary)]

end Vive.Compiler.Package.SourceContract
