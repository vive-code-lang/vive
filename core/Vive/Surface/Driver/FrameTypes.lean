-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Driver.FrameRequest
open Lean

private def aliasInfo (name : String → String) (key : String) (params : List String) (ty : Core.Ty) :
    String × Json := Id.run do
  match ty with
  | .integer (.interval n lo hi) =>
    if n == key then return ("domains",json [("bounds",.arr #[integerJson lo,integerJson hi])])
  | .integer (.fixed n rep) =>
    if n == key then return ("domains",json [("storage",toJson rep.spelling)])
  | _ => pure ()
  let resolved := Core.Declarations.typeJsonAs name ty
  return ("aliases",json [("params",toJson params),("resolved",Core.Declarations.asJson integerJson resolved)])

private def defaults (values : List (String × Int)) :=
  json (values.map fun (k,v) => (k,toJson (toString v)))

/-- Core checks the physical fields. The same source inventory used by
    constructors supplies named arguments and omitted integer values. -/
private def constructorInfo (shapes : Frame.RecordShapes) (calls : Frame.Callables)
    (r : Core.Declarations.Nominal) (row : Json) : Json := Id.run do
  let some shape := shapes.lookup? r.name | return row
  let mut row := row
  if r.constructible then
    -- Retain (*) as declared, even for an opaque or empty child.
    if let some (header :: _) := calls.typeOrigins[r.name]? then
      let selected := (Source.RecordMembers.selections header.words).2
      unless selected.isEmpty do row := row.setObjVal! "selections" (toJson selected)
    unless shape.constructorDefaults.isEmpty do
      row := row.setObjVal! "fieldDefaults" (defaults shape.constructorDefaults)
  if let .variant cases := shape.layout then
    let labels := r.alternatives.filterMap fun (tag,ts) => do
      guard (!ts.isEmpty)
      let fields ← cases[tag]?
      return (tag,toJson (fields.map Prod.fst))
    unless labels.isEmpty do row := row.setObjVal! "payloadNames" (json labels)
  return row

abbrev BindingFields := Source.Reachable.Paths → List (String × Json) × List String

structure FrameMetadata where
  -- A transparent alias can remain in the authored frame after checking.
  aliases? : Option Core.TypeScope
  fields : Option BindingFields → List String → List (String × Json)
  closure : Std.HashSet String → List String → Source.Reachable.Paths

/-- Index the external view once for the entire export group. The edges
    include readable fields and cases. Opaque fields have no outgoing edges. -/
def frameMetadata (i : Input) (types : Frame.TypeNames) (whole : Bool) (extra : List String)
    (qualified : Frame.TypeBindings := {}) (origin : String → String := id) : FrameMetadata :=
  let declared := i.checked.records.map (Core.Declarations.nominal i.checked.records none)
  let calls := i.files.publicCalls
  let scope := calls.typeScope
  let exported := if whole then (i.files.exports.getD i.root.file.get! {}).nominals else {}
  let labels := exported.labels
  let preferred := fun key => types.bindings.getD key key
  let encode := Core.Declarations.asJson integerJson
  let shapes := (i.files.frameImports.getD i.root.file.get! {}).shapes
  let written := Compiler.writtenTypes declared calls (Thunk.pure shapes)
    (Core.deferredIndex fun _ => i.files.exports.values) types.resolve
  let closure := Core.Declarations.typeClosure written.edges scope
  let effects := Core.DropEffects.headers i.checked.records
  let records := declared.zipWith (fun r raw =>
    let render := Thunk.mk fun _ =>
      let row := Compiler.disposalFacts effects raw <|
        constructorInfo shapes calls r (encode (Core.Declarations.nominalJsonAs preferred r))
      let row := (Compiler.publicEmptyValue? raw).elim row fun fields => row.setObjVal! "emptyValue" (defaults fields)
      if r.constructible then
        let order := raw.fields.filterMap fun f => if f.isOrderField then some f.name else none
        if order.isEmpty then row else row.setObjVal! "order" (toJson order)
      else row.setObjVal! "permissions" (Compiler.nominalPermissions i.checked.records raw)
    (r.name,("nominals",render))) i.checked.records
  let layouts := i.declarations.byteLayouts.map fun l =>
    (l.name,("byteLayouts",Thunk.mk fun _ => encode (JsonOutput.encode l)))
  let indexed := Std.HashMap.ofList (records ++ layouts)
  let info? := fun key => do
    if let some (kind,row) := indexed[key]? then return (kind,row.get)
    if let some p := calls.packets[key]? then return ("packets",Compiler.packetFields p)
    let (params,ty) ← scope.alias? key
    return aliasInfo preferred key params ty
  -- A whole signature can close over a private type before it has any workers.
  let roots := extra ++ exported.values
  let aliases? := if calls.aliases.any (fun l => l.words matches ["type",_,"=",_]) then some scope else none
  let fields := fun (select? : Option BindingFields) (used : List String) => Id.run do
    let fixed := Std.HashSet.ofList ((extra ++ used).filterMap Core.TypeExpr.nominalName?)
    let reached := closure (fixed.toList ++ roots ++ used)
    let (bindings,more) := select?.elim ([],[]) (· reached)
    let reached := if more.isEmpty then reached else closure (reached.toList ++ more)
    let mut groups : Std.HashMap String (List (String × Json)) := {}
    let mut origins := []
    for key in reached do
      let some (kind,info) := info? key | continue
      let info := written.addTo key info
      let source := origin key
      let others := (labels.spellings key).erase (preferred key)
      let captured := if fixed.contains key then [qualifiedType qualified (i.name ++ ".") key (preferred key)] else []
      for name in preferred key :: others ++ captured do
        groups := groups.alter kind fun rows => some ((name,info) :: rows.getD [])
        if source != key then origins := (name,toJson source) :: origins
    let bindings := if origins.isEmpty then bindings else ("typeOrigins",json origins) :: bindings
    return bindings ++ groups.toList.map fun (kind,rows) =>
      if kind == "nominals" || kind == "byteLayouts" then
        let ordered := rows.toArray.qsort fun a b => a.1 < b.1
        (kind,.arr (ordered.map fun (name,row) => row.setObjVal! "name" (toJson name)))
      else (kind,json rows)
  let visible := fun workers roots =>
    if written.relevant.isEmpty then closure roots else
      let headers := (i.root :: i.dependencies).flatMap (·.declarations.toList)
      let slots := Compiler.Package.Promises.slotIndex written headers
      closure (Compiler.Package.Promises.operands slots workers ++ roots)
  ⟨aliases?,fields,visible⟩

end Vive.Surface.Driver.FrameRequest
