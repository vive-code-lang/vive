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
    Json.opt "permissions" (if n.constructible then none else some (nominalPermissions records r)) ++
    Json.opt "fieldDefaults" defaults ++ Json.opt "emptyValue" r.emptyValue? ++
    [("order",toJson order),("payloads",toJson payloads),
     ("selections",toJson selections),("vtable",toJson r.vtable)]

private def nominalIndex (records : List Record) (frames : List Source.Declaration) :=
  let headers := Std.HashMap.ofList (frames.filterMap fun d =>
    if d.procedure.isSome then none else (dataName? d).map (·,d))
  Analysis.toMap records fun r => (r.name,Thunk.mk fun _ => nominalShape records r headers[r.name]?)

/-- Pass the lazy indexes into the lookup so each captured name shares the same scope. -/
private def lookupShape (index : Thunk (Std.HashMap String (Thunk Json))) (scope : Thunk TypeScope)
    (name : String) : Option Json :=
  (index.get[name]?).map (·.get) <|> (scope.get.alias? name).map fun (params,ty) =>
    Json.mkObj [("params",toJson params),("resolved",toJson (Declarations.typeJson ty))]

/-- Only layouts reachable from the selected declaration affect its promises. -/
private def referencedTypes (scope : Thunk TypeScope) (edges : Thunk Source.Reachable.Imports)
    (shape : String → Option Json) (roots : List String) (own : Option String) : List (String × Json) :=
  if roots.isEmpty then [] else
  let used := Declarations.typeClosure edges.get scope.get roots
  let facts := (own.elim used used.erase).toList.filterMap fun name => (shape name).map (name,·)
  if facts.isEmpty then [] else [("referencedTypes",Json.mkObj facts)]

/-- A public layout reveals its states and exposed labels. Private fields
    keep their positions and types without publishing their names. -/
private def frameRows (exports : List Surface.Package.ExportedName) (frames : List Source.Declaration)
    (refs : List String → Option String → List (String × Json)) : Result (List (String × String × Json)) := do
  if exports.isEmpty then return []
  let labels := Thunk.mk fun _ => Analysis.groupRows exports fun e => (e.symbol,e.name)
  let mut rows := []
  for d in frames do
    let "frame" :: key :: _ := d.words | continue
    let some names := labels.get[key]? | continue
    let parsed ← Frontend.Layouts.schema (d.header.file.getD "") {} d
    for f in parsed.rev do
      let roots := Surface.Driver.typeRoots (f.fields.filterMap (·.type))
      let shape := (frameLayout f).mergeObj (Json.mkObj (refs roots none))
      rows := names.map (fun name => (name,"type",shape)) ++ rows
  return rows

private def includeTypes (frames : FrameNames) (refs : List String → Option String → List (String × Json)) :
    Json → List String → Json := fun row types =>
  let roots := Surface.Driver.typeRoots types
  let (layouts,slots) := frames.section [] roots false
  -- The family's generated layouts already occupy "frames".
  let frames := layouts.map fun (_,v) => ("referencedFrames",v)
  row.mergeObj (Json.mkObj (frames ++ refs (roots ++ Surface.Driver.typeRoots slots) none))

/-- Resolve each annotation once across the selected signatures. -/
def slotIndex (written : WrittenTypes) (frames : List Source.Declaration) : SlotTypes :=
  if written.relevant.isEmpty then {} else
  let procs := frames.filterMap (·.procedure)
  let raw := Std.HashSet.ofList (procs.flatMap fun p => p.frame.withTypes fun get => p.frame.formals.filterMap get)
  let types := Std.HashMap.ofList (raw.toList.filterMap fun s => (slotType? written.relevant.contains s).map (s,·))
  if types.isEmpty then {} else .ofList (procs.filterMap fun p => do
    let slots := slotTypes p.frame fun s => types[s]?
    guard (!slots.isEmpty)
    return (Source.Targets.name p.name,slots))

def dataLabels (identity : String) (modules : List Surface.Package.Interface)
    (field : Source.FileExports → Source.Symbols) : Source.LabelIndex :=
  let entries := Surface.Package.exportedNames identity modules fun m => field m.exports
  Analysis.groupRows entries fun e => (e.symbol,e.name)

/-- Lookup workers carry a word index. Their source headers give the result
    type and any offsets table a caller needs to iterate individual rows. -/
private def tableRows (labels : Source.LabelIndex) (frames : List Source.Declaration)
    (wanted : String → Bool) : List (String × String × Json) :=
  if labels.isEmpty then [] else frames.flatMap fun d =>
    match d.tableHeader with
    | ["static","table",key] =>
      let names := (labels.getD key []).filter wanted
      names.map fun name => (name,"table",staticTableShape d)
    | "table" :: key :: ty :: rest =>
      let names := (labels.getD key [] ++ labels.columnNames key).filter wanted
      let offsets := match rest with
        | ["offsets",index,width] => [("offsets",Json.mkObj [("table",toJson index),("type",toJson width)])]
        | _ => []
      let row := Json.mkObj (("type",toJson ty) :: offsets)
      names.map fun name => (name,"table",row)
    | _ => []

/-- Code members are constants. Attribute columns expose their types. -/
private def codeRows (labels : Source.LabelIndex) (frames : List Source.Declaration)
    (wanted : String → Bool) : Result (List (String × String × Json)) := do
  if labels.isEmpty then return []
  let mut rows := []
  for d in frames do
    let "codes" :: key :: _ := d.header.words | continue
    let names := (labels.getD key []).filter wanted
    if names.isEmpty then continue
    let columns := Surface.Frame.CodeColumns.schema? d
    let group ← Surface.Frame.CodeGroup.read d columns.isSome
    let row := codeFamily group columns
    for name in names do rows := (name,"codes",row) :: rows
  return rows

/-- Admission and inspection use the same retained definitions, even at a reexport. -/
def published (identity : String) (modules : List Surface.Package.Interface) (units : List Unit)
    (templates : Surface.Package.Templates) (bindings : Surface.Package.TemplateBindings)
    (pinned? : Option Json := none) :
    List Published × DeclarationRows :=
  let frames := units.flatMap fun u => u.headers.flatMap (·.declarations.toList)
  let calls := (frames.foldl Surface.Frame.Callables.withType {}).bindAliases
  let records := units.flatMap (·.records)
  let written := Thunk.mk fun _ =>
    let shapes := Thunk.mk fun _ => frames.foldl Surface.Frame.RecordShapes.declare {}
    writtenTypes (records.map (Declarations.nominal records none)) calls shapes
  let slots := if calls.aliasScope.isNone then {} else slotIndex written.get frames
  let (workers,find) := publish identity modules (units.flatMap (·.members)) frames (units.flatMap (·.slices)) slots
  (workers,fun wanted => do
    let forms := Surface.Package.exportedNames identity modules (·.exports.templates)
    let selected := forms.filterMap fun e => do
      let group? := e.localName.dropPrefix? (Surface.Frame.Logical.publicKey "")
      let name := {e with localName := group?.elim e.localName (·.toString)}.name
      guard (wanted name)
      return (e.symbol,name,if group?.isSome then "signature" else "template")
    let files ← if selected.isEmpty then pure {} else reviewInputs units templates bindings
    let scope := Thunk.mk fun _ => calls.typeScope
    let index := Thunk.mk fun _ => nominalIndex records frames
    let shape := fun key => do
      if let some info := lookupShape index scope key then
        let row := written.get.addTo key info
        return (calls.packets[key]?).elim row fun fields => row.setObjVal! "packet" (packetFields fields)
      let d ← calls.byteLayouts[key]?
      let layout ← (ByteFields.parse d.words).toOption
      return Declarations.asJson Surface.Driver.integerJson (JsonOutput.encode layout)
    let edges := Thunk.mk fun _ => written.get.edges
    let refs := referencedTypes scope edges shape
    let exports := Surface.Package.exportedNames identity modules (·.nominals)
    let named := Std.HashSet.ofList (exports.map (·.symbol))
    let saved := fun (j : Option Json) key => j.bind fun x => (x.getObjVal? key).toOption
    let params := fun (w : Published) (claim? : Option Json) =>
      -- A newly public name must not drop an earlier pin of its unnamed layout.
      let prior := saved claim? "referencedTypes"
      let roots := (Declarations.typeReferences (w.worker.signature.args.map (·.ty))).filter fun n =>
        !named.contains n || prior.any fun s => (s.getObjVal? n).isOk
      let args := (slots.getD w.worker.signature.name []).flatMap (·.2.names)
      refs (args ++ roots) none
    let inputs := workers.flatMap fun w =>
      if !wanted w.name then [] else
        (params w (saved pinned? w.name)).map fun (k,v) => (w.name,k,v)
    let visible := exports.filter fun e => wanted e.name
    let inputs := inputs ++ (← frameRows visible frames refs)
    let types := visible.flatMap fun e =>
      let row := (shape e.symbol).toList.map fun self =>
        (e.name,"type",self.mergeObj (Json.mkObj (refs [e.symbol] (some e.symbol))))
      let offered := e.source.exports.inherent.getD e.symbol {}
      let claims := saved (saved pinned? e.name) "methods"
      if claims.isNone && (pinned?.isSome || offered.isEmpty) then row else
      let methods := offered.toList.filterMap fun (label,key) => do
        let claim? := saved claims label
        guard (claims.isNone || claim?.isSome)
        let w ← find label key
        let facts := offer w.worker w.shape
        return (label,facts.mergeObj (Json.mkObj (params w claim?)))
      (e.name,"methods",Json.mkObj methods) :: row
    let tables := tableRows (dataLabels identity modules (·.tables)) frames wanted
    let codes ← codeRows (dataLabels identity modules (·.codes)) frames wanted
    let types := inputs ++ types ++ tables ++ codes
    if selected.isEmpty then return types
    let (shapes,_) ← Surface.Driver.templateFacts files (.ofList (selected.map fun e => (e.1,e.1)))
      (close := includeTypes {layouts := files.publicCalls.frames} refs)
    return types ++ selected.filterMap fun (key,name,kind) =>
      (shapes.getObjVal? key).toOption.map (name,kind,·))

end Vive.Compiler.Package.Promises
