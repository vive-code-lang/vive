-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises.Integer
import Vive.Compiler.Package.Promises.Frame
import Vive.Core.Requirements.Predicate
import Vive.Surface.Package.Archive
import Vive.Surface.SyntaxJson

/-! Export commitments refer to admission facts. Locations, private locals,
    emitted symbols and optional optimizer summaries do not participate. -/
namespace Vive.Compiler.Package.Promises
open Lean
open Core (Result)

def slot (s : Core.Slot) : Json := Id.run do
  let mut row := Json.mkObj [("name",toJson s.name),("type",toJson s.ty)]
  if let some b := s.brand then row := row.setObjVal! "brand" (toJson b)
  if let some o := s.origins then
    let relation := match o with
      | .exact .. => "from" | .product .. => "both" | .alternatives .. => "any"
    row := row.setObjVal! relation (toJson o.roots)
  return row

def frame (d : Core.Proc) (logical : Option Json) : Json :=
  let row := Json.mkObj [("parameters",toJson d.params),("slots",toJson (d.args.map slot)),
    ("entry",toJson ((d.args.filter (·.live)).map (·.name))),("success",toJson d.yes),("refusal",toJson d.no)]
  let row := if d.capabilities.used then row.setObjVal! "protocol" (toJson d.capabilities) else row
  let row := if d.floatFamily then row.setObjVal! "floatFamily" (toJson true) else row
  let row := if d.isMethod then row.setObjVal! "method" (toJson true) else row
  let row := if let some m := d.interfaceMember then row.setObjVal! "interface" (toJson m) else row
  let row := if !d.childWindows.isEmpty then row.setObjVal! "windows" (toJson d.childWindows) else row
  let row := if let some value := logical then row.setObjVal! "logical" value else row
  row

def unique (items : List Json) : Json :=
  .arr ((Std.TreeMap.ofList (items.map fun x => (x.compress,x))).toList.map Prod.snd).toArray

def requirement (u : Core.Requirements.Use) : Json :=
  let pred := match u.goal with
    | .binding call =>
        Json.mkObj [("binding",Json.mkObj [("method",toJson call.name),("types",toJson call.types)])]
    | goal => toJson goal
  u.selectedBody.elim pred (fun app => Json.mkObj [("goal",pred),("when",toJson app)])

def needs (m : Member) : List Json :=
  let bounds := (Core.Requirements.bounds (clientSignature m.signature)).map fun (k,n) =>
    toJson (Core.Requirements.Predicate.property k (.var n))
  let bounds := if m.signature.spawn? == some true then toJson "spawn" :: bounds else bounds
  m.requirements.foldl (fun acc u => requirement u :: acc) bounds

def guarantees (m : Member) : List String :=
  let props := [("withoutRefusal",m.withoutRefusal),("faultFree",!m.mayFault),
                ("workerSafe",m.workerSafe),("isolated",m.abi.isolated),("deadlockFree",m.signature.deadlockFree)]
  (props.filter Prod.snd).map Prod.fst

/-- Allocation sites are private. A public bound distinguishes any
    newly created resource from the exact paths of borrowed inputs. -/
def external : Core.Effects.Identity → Core.Effects.Identity
  | .fresh _ => .fresh []
  | id => id

def effects (m : Member) : Option Json :=
  if m.abi.isolated then some (.arr #[]) else
  m.abi.resourceFlow.map fun flow => unique (flow.effects.map fun e =>
    toJson {e with resource := external e.resource, mode := external e.mode})

def offer (m : Member) (logical : Option Json) : Json :=
  let row := Json.mkObj [("frame",frame (clientSignature m.signature) logical),("requires",unique (needs m)),
    ("ensures",toJson (guarantees m)),("readOnly",toJson m.abi.readOnly),
    ("bankWrites",toJson m.abi.byteBankWrites),("trust",toJson m.abi.grants)]
  (effects m).elim row (row.setObjVal! "effects")

def schemeOffer (scheme : Surface.Package.SourceScheme) : Json :=
  let header := Surface.SyntaxJson.numericScheme scheme.unit.declarations[0]!
  Json.mkObj [("frame",header),("numeric",toJson scheme.requirements),("effects",.arr #[])]

def publicName (d : Core.Proc) := if d.linkageOrigin.isSome then d.sourceName else d.name

/-- A saved contract includes permissions that physical occupancy cannot distinguish. -/
def logicalShape? (frame : Source.Signature) : Option Json := do
  let layout ← frame.logical
  let edits := (frame.formals.filter (·.mode == .edit)).map (·.name)
  return (toJson layout).setObjVal! "edits" (toJson edits)

def headerShapes (u : Compiler.Package.Unit) : Std.HashMap String Json := Id.run do
  let mut shapes := {}
  for module in u.headers do
    for header in module.declarations do
      let some proc := header.procedure | continue
      let some shape := logicalShape? proc.frame | continue
      shapes := shapes.insert (Source.Targets.name proc.name) shape
  return shapes

structure Catalog where
  shapes : Std.HashMap String Json
  schemes : Json

def Catalog.extend (c : Catalog) (wanted : String → Bool) (module : Surface.Package.Interface) : Catalog :=
  let shapes := module.members.fold (init := c.shapes) fun acc n f =>
    if f.public && wanted (module.name ++ "." ++ n) then
      acc.insert (Surface.Package.memberName module.package module.name n) f.api
    else acc
  let schemes := module.schemes.fold (init := c.schemes) fun acc n scheme =>
    let name := module.name ++ "." ++ n
    if wanted name then acc.setObjVal! name (schemeOffer scheme) else acc
  ⟨shapes,schemes⟩

def catalog (u : Compiler.Package.Unit) (logical : Json) (wanted : String → Bool) : Result Catalog := do
  (← Surface.Package.jsonPairs logical).foldlM (fun c (_,api) => do
    return c.extend wanted (← Surface.Package.Interface.fromApi api)) ⟨headerShapes u,Json.mkObj []⟩

def Catalog.add (c : Catalog) (wanted : String → Bool) (result : Json) (m : Member) : Result Json := do
  let d := m.signature
  let name := publicName d
  if d.isPrivate || !wanted name then return result
  if (result.getObjVal? name).isOk then throw s!"ambiguous public procedure {name}"
  return result.setObjVal! name (offer m c.shapes[d.name]?)

def describe (u : Compiler.Package.Unit) (logical : Json) (names : Option (List String)) : Result Json := do
  let selected := names.map Std.HashSet.ofList
  let wanted := fun n => selected.all (·.contains n)
  let c ← catalog u logical wanted
  let result ← u.members.foldlM (c.add wanted) c.schemes
  (names.getD []).forM fun name =>
    unless (result.getObjVal? name).isOk do throw s!"no public procedure {name}"
  return result

/-- Compare labels and numeric spellings directly. Structured obligations
    use their canonical JSON spelling as a set key. -/
inductive Item where
  | label (name : String)
  | number (text : String)
  | document (text : String)
  deriving Hashable, DecidableEq

def item : Json → Item
  | .str s => .label s
  | .num n => .number (toString n)
  | x => .document x.compress

def included (xs ys : Json) (message : String) : Result _root_.Unit := do
  let known := Std.HashSet.ofList ((← ys.getArr?).toList.map item)
  for value in ← xs.getArr? do
    unless known.contains (item value) do throw (message ++ value.compress)

def checkNeeds (old current : Json) (message : String) : Result _root_.Unit := do
  let prior := IntegerNeed.partition (← old.getArr?)
  let next := IntegerNeed.partition (← current.getArr?)
  included next.1 prior.1 message
  IntegerNeed.check prior.2 next.2 message

def checkField (name key : String) (old current : Json) : Result _root_.Unit := do
  let field := name ++ "." ++ key
  match key with
  | "frame" => unless same current old do throw s!"{field} changed. Compare 'vive package contract --entry {name}'"
  | "numeric" =>
    let prior ← fromJson? (α := Surface.NumericRequirements) old
    unless prior.implies (← fromJson? current) do
      throw s!"{field} now needs {current.compress}"
  | "requires" => checkNeeds old current (field ++ " now needs ")
  | "ensures" | "readOnly" => included old current (field ++ " no longer provides ")
  | _ => included current old (field ++ " now needs ")

def checkEntry (name : String) (promise facts : Json) : Result _root_.Unit := do
  (← Surface.Package.jsonPairs promise).forM fun (key,old) => do
    let .ok current := facts.getObjVal? key | throw s!"{name}.{key} is unknown"
    checkField name key old current

/-- A replacement can require less and guarantee more. Frame obligations
    are invariant because callers check both exits against those exact slots. -/
def check (u : Compiler.Package.Unit) (logical expected : Json) : Result _root_.Unit := do
  let promises ← Surface.Package.jsonPairs expected
  let actual ← describe u logical (some (promises.map Prod.fst))
  promises.forM fun (name,promise) => do
    checkEntry name promise (← actual.getObjVal? name)

end Vive.Compiler.Package.Promises
