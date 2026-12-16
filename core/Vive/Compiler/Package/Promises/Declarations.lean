-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Methods
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Sources
import Vive.Surface.Driver.TemplateFacts
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Core.DeferredIndex
import Vive.Compiler.FrameFacts

namespace Vive.Compiler.Package.Promises
open Core Lean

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
    Json.opt "fieldDefaults" defaults ++ Json.opt "emptyValue" (publicEmptyValue? r) ++
    [("order",toJson order),("payloads",toJson payloads),
     ("selections",toJson selections),("vtable",toJson r.vtable)]

private def nominalIndex (records : List Record) (frames : List Source.Declaration) :=
  let headers := Std.HashMap.ofList (frames.filterMap fun d =>
    if d.procedure.isSome then none else (Surface.Frame.TypeNames.declared? d).map (·,d))
  let effects := DropEffects.headers records
  Analysis.toMap records fun r => (r.name,Thunk.mk fun _ => disposalFacts effects r (nominalShape records r headers[r.name]?))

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

private def includeTypes (frames : FrameNames) (refs : List String → Option String → List (String × Json)) :
    Json → List String → Json := fun row types =>
  let roots := Surface.Driver.typeRoots types
  let (layouts,slots) := frames.section [] roots false
  -- The family's generated layouts already occupy "frames".
  let frames := layouts.map fun (_,v) => ("referencedFrames",v)
  row.mergeObj (Json.mkObj (frames ++ refs (roots ++ Surface.Driver.typeRoots slots) none))

/-- Equal source names in distinct files can carry separate obligations. -/
def reference (d : Proc) :=
  d.linkageOrigin.getD d.origin ++ "::" ++ d.sourceName

/-- Keep dispatch keys in the same order for source review and authored promises. -/
def methodBindings (target : String → Json) (b : ProcedureBindings) : Json :=
  Json.mkObj [
    ("default",toJson b.hasDefault),
    ("targets",unique (b.targets.map fun (ts,n) => toJson (ts,target n))),
    ("receivers",unique (b.receivers.map fun (t,n) => toJson (t,target n))),
    ("families",unique (b.families.map fun (n,f) => toJson (n,f.params,f.associated,target f.target)))]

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

/-- A frame, code family or table keeps its owner at a reexport. Only
    selected labels need the checked header or its reachable slot types. -/
private def dataRows (identity : String) (modules : List Surface.Package.Interface)
    (exports : List Surface.Package.ExportedName) (frames : List Source.Declaration)
    (refs : List String → Option String → List (String × Json)) : DeclarationRows := fun wanted => do
  let labels := fun (es : List Surface.Package.ExportedName) =>
    Analysis.groupRows es fun e => (e.symbol,e.name)
  let tables := labels (Surface.Package.exportedNames identity modules (·.exports.tables))
  let codes := labels (Surface.Package.exportedNames identity modules (·.exports.codes))
  if exports.isEmpty && tables.isEmpty && codes.isEmpty then return []
  let layouts := Thunk.mk fun _ => labels exports
  let mut rows := []
  for d in frames do
    let (names,field,row) ← match d.words with
      | "frame" :: key :: _ => do
        let some names := layouts.get[key]? | continue
        let f :: _ := (← Frontend.Layouts.schema (d.header.file.getD "") {} d).rev | continue
        let roots := Surface.Driver.typeRoots (f.fields.filterMap (·.type))
        pure (names,"type",(frameLayout f).mergeObj (Json.mkObj (refs roots none)))
      | "codes" :: key :: _ => do
        let names := (codes.getD key []).filter wanted
        if names.isEmpty then continue
        let columns := Surface.Frame.CodeColumns.schema? d
        let group ← Surface.Frame.CodeGroup.read d columns.isSome
        pure (names,"codes",codeFamily group columns)
      | ["static","table",key] => do
        let names := (tables.getD key []).filter wanted
        if names.isEmpty then continue
        pure (names,"table",staticTableShape d)
      | "table" :: key :: _ => do
        if d.isCodeColumn then continue
        let names := (tables.getD key [] ++ Source.LabelIndex.columnNames tables key).filter wanted
        if names.isEmpty then continue
        let _ :: _ :: ty :: rest := d.tableHeader | continue
        let offsets := match rest with
          | ["offsets",index,width] => [("offsets",Json.mkObj [("table",toJson index),("type",toJson width)])]
          | _ => []
        pure (names,"table",Json.mkObj (("type",toJson ty) :: offsets))
      | _ => continue
    for name in names do rows := (name,field,row) :: rows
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
  let members := units.flatMap (·.members)
  let (workers,find) := publish identity modules members frames (units.flatMap (·.slices)) slots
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
    let methods := Analysis.Associations.table (← mergeMethods units)
    -- Open implementations can constrain their arguments. Preserve the
    -- positions without publishing a private worker's parameter names.
    let bounds := Core.deferredIndex fun _ => Std.HashMap.ofList <| members.filterMap fun m => do
      let d := m.signature
      guard (!d.bounds.isEmpty)
      return (d.name,unique (d.bounds.map fun (k,n) => toJson (d.params.idxOf n,k)))
    let target := fun n =>
      let owner? := (find n n).map fun w => reference w.worker.signature
      Json.mkObj (Json.opt "definition" owner? ++ Json.opt "bounds" bounds.get[n]?)
    let choices := fun (d : Proc) => Id.run do
      -- A caller can also pin a generic before its first exact override.
      let default? : Option ProcedureBindings := if d.params.isEmpty then none else some {hasDefault := true}
      let some b := methods[d.name]? <|> default? | return none
      let types := b.targets.flatMap Prod.fst ++ b.receivers.map Prod.fst ++
        b.families.flatMap (fun (n,f) => Ty.named n [] :: f.associated)
      return some ((methodBindings target b).mergeObj (Json.mkObj (refs (Declarations.typeReferences types) none)))
    let params := fun (w : Published) (claim? : Option Json) =>
      -- A newly public name must not drop an earlier pin of its unnamed layout.
      let prior := saved claim? "referencedTypes"
      let roots := (Declarations.typeReferences (w.worker.signature.args.map (·.ty))).filter fun n =>
        !named.contains n || prior.any fun s => (s.getObjVal? n).isOk
      let args := (slots.getD w.worker.signature.name []).flatMap (·.2.names)
      let bindings? := if pinned?.isNone || (saved claim? "bindings").isSome then choices w.worker.signature else none
      Json.opt "bindings" bindings? ++ refs (args ++ roots) none
    let inputs := workers.flatMap fun w =>
      if !wanted w.name then [] else
        (params w (saved pinned? w.name)).map fun (k,v) => (w.name,k,v)
    let visible := exports.filter fun e => wanted e.name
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
    let headers ← dataRows identity modules visible frames refs wanted
    let types := inputs ++ headers ++ types
    if selected.isEmpty then return types
    let (shapes,_) ← Surface.Driver.templateFacts files (.ofList (selected.map fun e => (e.1,e.1)))
      (close := includeTypes {layouts := files.publicCalls.frames} refs)
    return types ++ selected.filterMap fun (key,name,kind) =>
      (shapes.getObjVal? key).toOption.map (name,kind,·))

end Vive.Compiler.Package.Promises
