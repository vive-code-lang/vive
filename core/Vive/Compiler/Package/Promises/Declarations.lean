-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Sources
import Vive.Surface.Driver.TemplateFacts
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Compiler.FrameFacts

namespace Vive.Compiler.Package.Promises
open Core Lean

def dataName? (d : Source.Declaration) : Option String := do
  let words := (Source.recordModifiers d.header.words).2.2
  let words := if words.head? == some "static" then words.tail else words
  let kind :: name :: _ := words | none
  guard (kind != "import" && kind != "frame")
  return Source.Targets.name name

/-- The record a caller can construct or inspect, including source defaults. -/
def nominalShape (records : List Record) (r : Record) (h : Option Source.Declaration) : Json :=
  let n := Declarations.nominal records none r
  let selections := h.toList.flatMap fun d => (Source.RecordMembers.selections d.words).2
  let visible := n.constructible || r.openCases
  let defaults := if n.constructible then h.bind (·.fieldDefaults?) else none
  let order := if visible then (r.fields.filter (·.isOrderField)).map (·.name) else []
  let payloads := if visible && !r.cases.isEmpty then r.fields.map (·.name) else []
  (toJson {n with disposer := none}).mergeObj <| Json.mkObj <|
    Json.opt "fieldDefaults" defaults ++ Json.opt "emptyValue" r.emptyValue? ++
    [("order",toJson order),("payloads",toJson payloads),
     ("selections",toJson selections),("vtable",toJson r.vtable)]

private def nominalIndex (records : List Record) (frames : List Source.Declaration) :=
  let headers := Std.HashMap.ofList (frames.filterMap fun d =>
    if d.procedure.isSome then none else (dataName? d).map (·,d))
  Analysis.toMap records fun r => (r.name,Thunk.mk fun _ => nominalShape records r headers[r.name]?)

/-- Close each form over its own type and frame references. Adding an unrelated declaration
    cannot change another form's pin. -/
private def includeTypes (frames : FrameNames) (scope : TypeScope) (records : List Record)
    (shape : String → Option Json) : Json → List String → Json :=
  let edges := Thunk.mk fun _ => Declarations.typeEdges (records.map (Declarations.nominal records none))
  fun row types => Id.run do
    let roots := Surface.Driver.typeRoots types
    if roots.isEmpty then return row
    let (layouts,slots) := frames.section [] roots false
    let used := Declarations.typeClosure edges.get scope (roots ++ Surface.Driver.typeRoots slots)
    let shapes := used.toList.filterMap fun name => (shape name).map (name,·)
    -- The family's generated layouts already occupy "frames".
    let row := layouts.foldl (fun r (_,v) => r.setObjVal! "referencedFrames" v) row
    return if shapes.isEmpty then row else row.setObjVal! "referencedTypes" (Json.mkObj shapes)

/-- Admission and inspection use the same retained definitions, even at a reexport. -/
def published (identity : String) (modules : List Surface.Package.Interface) (units : List Unit)
    (templates : Surface.Package.Templates) (bindings : Surface.Package.TemplateBindings) :
    List Published × DeclarationRows :=
  let frames := units.flatMap fun u => u.headers.flatMap (·.declarations.toList)
  let workers := publish identity modules (units.flatMap (·.members)) frames (units.flatMap (·.slices))
  (workers,fun wanted => do
    let forms := Surface.Package.exportedNames identity modules (·.exports.templates)
    let selected := forms.filterMap fun e => do
      let group? := e.localName.dropPrefix? (Surface.Frame.Logical.publicKey "")
      let name := {e with localName := group?.elim e.localName (·.toString)}.name
      guard (wanted name)
      return (e.symbol,name,if group?.isSome then "signature" else "template")
    let files ← if selected.isEmpty then pure {} else reviewInputs units templates bindings
    let scope := Thunk.mk fun _ =>
      let calls := if selected.isEmpty then frames.foldl Surface.Frame.Callables.withType {} else files.publicCalls
      calls.bindAliases.typeScope
    let records := units.flatMap (·.records)
    let index := Thunk.mk fun _ => nominalIndex records frames
    let shape := fun name =>
      (index.get[name]?).map (·.get) <|> (scope.get.alias? name).map fun (params,ty) =>
        Json.mkObj [("params",toJson params),("resolved",toJson (Declarations.typeJson ty))]
    let types := (Surface.Package.exportedNames identity modules (·.nominals)).filterMap fun e => do
      guard (wanted e.name)
      return (e.name,"type",← shape e.symbol)
    if selected.isEmpty then return types
    let (shapes,_) ← Surface.Driver.templateFacts files (.ofList (selected.map fun e => (e.1,e.1)))
      (close := includeTypes {layouts := files.publicCalls.frames} scope.get records shape)
    return types ++ selected.filterMap fun (key,name,kind) =>
      (shapes.getObjVal? key).toOption.map (name,kind,·))

end Vive.Compiler.Package.Promises
