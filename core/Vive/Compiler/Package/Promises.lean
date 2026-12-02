-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import Vive.Surface.Package.Interface
import Vive.Surface.SyntaxJson

/-! Export commitments refer to admission facts. Locations, private locals,
    emitted symbols and optional optimizer summaries do not participate. -/
namespace Vive.Compiler.Package.Promises
open Lean
open Core (Result)

private def slot (s : Core.Slot) : Json := Id.run do
  let mut row := Json.mkObj [("name",toJson s.name),("type",toJson s.ty)]
  if let some b := s.brand then row := row.setObjVal! "brand" (toJson b)
  if let some o := s.origins then
    let relation := match o with
      | .exact .. => "from" | .product .. => "both" | .alternatives .. => "any"
    row := row.setObjVal! relation (toJson o.roots)
  return row

private def frame (d : Core.Proc) (logical : Option Json) : Json := Id.run do
  let mut row := Json.mkObj [("parameters",toJson d.params),("slots",toJson (d.args.map slot)),
    ("entry",toJson ((d.args.filter (·.live)).map (·.name))),("success",toJson d.yes),("refusal",toJson d.no)]
  if d.capabilities.used then row := row.setObjVal! "protocol" (toJson d.capabilities)
  if d.floatFamily then row := row.setObjVal! "floatFamily" (toJson true)
  if d.isMethod then row := row.setObjVal! "method" (toJson true)
  if let some m := d.interfaceMember then row := row.setObjVal! "interface" (toJson m)
  if !d.childWindows.isEmpty then row := row.setObjVal! "windows" (toJson d.childWindows)
  if let some value := logical then row := row.setObjVal! "logical" value
  return row

private def unique (items : List Json) : Json :=
  .arr ((Std.TreeMap.ofList (items.map fun x => (x.compress,x))).toList.map Prod.snd).toArray

private def offer (m : Member) (logical : Option Json) : Json := Id.run do
  let d := clientSignature m.signature
  let mut needs := (Core.Requirements.bounds d).map fun (k,n) =>
    toJson (Core.Requirements.Predicate.property k (.var n))
  for u in m.requirements do
    let pred := toJson u.goal
    needs := (u.selectedBody.elim pred (fun app => Json.mkObj [("goal",pred),("when",toJson app)])) :: needs
  let props := [("withoutRefusal",m.withoutRefusal),("faultFree",!m.mayFault),
                ("workerSafe",m.workerSafe),("isolated",m.abi.isolated),("deadlockFree",d.deadlockFree)]
  let row := Json.mkObj [("frame",frame d logical),("requires",unique needs),
    ("ensures",toJson ((props.filter Prod.snd).map Prod.fst)),("readOnly",toJson m.abi.readOnly),
    ("bankWrites",toJson m.abi.byteBankWrites),("trust",toJson m.abi.grants)]
  if m.abi.isolated then return row.setObjVal! "effects" (.arr #[])
  if let some flow := m.abi.resourceFlow then
    -- Allocation sites are private. A public bound distinguishes any
    -- newly created resource from the exact paths of borrowed inputs.
    let external : Core.Effects.Identity → Core.Effects.Identity
      | .fresh _ => .fresh []
      | id => id
    let events := flow.effects.map fun e =>
      toJson {e with resource := external e.resource, mode := external e.mode}
    return row.setObjVal! "effects" (unique events)
  return row

def describe (u : Compiler.Package.Unit) (logical : Json) (names : Option (List String)) : Result Json := do
  let selected := names.map Std.HashSet.ofList
  let wanted := fun n => selected.all (·.contains n)
  let mut shapes : Std.HashMap String Json := {}
  let mut result := Json.mkObj []
  for module in u.headers do
    for header in module.declarations do
      let some proc := header.procedure | continue
      let some layout := proc.frame.logical | continue
      shapes := shapes.insert (Source.Targets.name proc.name) (toJson layout)
  for (_,api) in ← Surface.Package.jsonPairs logical do
    let module ← Surface.Package.Interface.fromApi api
    for (n,f) in module.members do
      if !f.public || !wanted (module.name ++ "." ++ n) then continue
      let symbol := Surface.Package.memberName module.package module.name n
      shapes := shapes.insert symbol f.api
    for (n,scheme) in module.schemes do
      let name := module.name ++ "." ++ n
      if wanted name then
        let header := Surface.SyntaxJson.numericScheme scheme.unit.declarations[0]!
        result := result.setObjVal! name (Json.mkObj [
          ("frame",header),("numeric",toJson scheme.requirements),("effects",.arr #[])])
  for m in u.members do
    let d := m.signature
    let name := if d.linkageOrigin.isSome then d.sourceName else d.name
    if d.isPrivate || !wanted name then continue
    if (result.getObjVal? name).isOk then throw s!"ambiguous public procedure {name}"
    result := result.setObjVal! name (offer m shapes[d.name]?)
  for name in names.getD [] do
    unless (result.getObjVal? name).isOk do throw s!"no public procedure {name}"
  return result

private def included (xs ys : Json) (message : String) : Result _root_.Unit := do
  let known := Std.HashSet.ofList ((← ys.getArr?).toList.map Json.compress)
  for item in ← xs.getArr? do
    unless known.contains item.compress do throw (message ++ item.compress)

/-- A replacement can require less and guarantee more. Frame obligations
    are invariant because callers check both exits against those exact slots. -/
def check (u : Compiler.Package.Unit) (logical expected : Json) : Result _root_.Unit := do
  let promises ← Surface.Package.jsonPairs expected
  let actual ← describe u logical (some (promises.map Prod.fst))
  for (name,promise) in promises do
    let facts ← actual.getObjVal? name
    for (key,old) in ← Surface.Package.jsonPairs promise do
      let field := name ++ "." ++ key
      let .ok current := facts.getObjVal? key | throw s!"{field} is unknown"
      match key with
      | "frame" => unless current == old do throw s!"{field} changed. Compare 'vive package contract --entry {name}'"
      | "numeric" =>
        let prior ← fromJson? (α := Surface.NumericRequirements) old
        unless prior.implies (← fromJson? current) do
          throw s!"{field} now needs {current.compress}"
      | "ensures" | "readOnly" => included old current (field ++ " no longer provides ")
      | _ => included current old (field ++ " now needs ")

end Vive.Compiler.Package.Promises
