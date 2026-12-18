-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.PackedLayout
import Vive.Surface.Frame.InputEdits
import Vive.Surface.Syntax.Cursor

/-! Capture coordinates and resolve a named place through records,
    indexed storage and packed views. -/
namespace Vive.Surface.Frame

abbrev PlaceIndices := Std.TreeMap String PlaceIndex

/-- Header selection precedes lexical resolution. Resolve a named
    coordinate with the same aliases available to a local expression. -/
def placeCoordinate (c : Cursor) : Expr → Expr
  | .name t => c.placeExpr t
  | e => e

/-- Collection traversal has a stable counter even if the body edits
    its named ordinal. Use that counter as the captured place index. -/
def PlaceBinding.element? (source : Expr) (item : Token) : Option PlaceBinding := do
  let (root,fields) ← source.placePath? id <|> source.namedSelector? id
  return ⟨root,fields,.alias item,[(.name item,[])]⟩

/-- Sibling bindings share a snapshot of each named coordinate until
    another expression can edit the word. -/
def PlaceBinding.capture [Monad m] (b : PlaceBinding) (seen : PlaceIndices)
    (physical : String → String) (save : Expr → m PlaceIndex) : m (List PlaceIndex × PlaceIndices) := do
  let mut seen := seen
  let mut indices := #[]
  for (position,_) in b.items do
    let position := position.bytePosition?.getD position
    if mayEdit position then seen := {}
    let key? := position.bareName?.map (physical ·.text)
    if let some idx := key?.bind (fun k => seen[k]?) then indices := indices.push idx
    else
      let idx ← save position
      if let some k := key? then seen := seen.insert k idx
      indices := indices.push idx
  return (indices.toList,seen)

/-- A physical prefix can replace a group or insert implicit children.
    Keep the sites of the written selectors that follow it. -/
def locatedFields (names : List String) (written : List Token) (site : Site := default) : List Token :=
  if written.map Token.text == names then written else
  (names.foldr (fun name (out,keys) => match keys with
    | key::rest => if key.text == name then (key::out,rest) else (site.token name::out,keys)
    | [] => (site.token name::out,[])) ([],written.reverse)).1

private def cellPayload (p : NamedPlace) (ty : String) : NamedPlace :=
  {p with ty, items := p.items ++ [(.literal 0,[])]}

private def selectFields (calls : Callables) (shapes : RecordShapes) (start : NamedPlace)
    (written : List Token) : Except String NamedPlace := do
  let mut path := start
  for key in written do
    let owner := (shapes.owner? path.ty (.field key.text)).getD {}
    if let some elem := owner.resident then path := cellPayload path elem
    let step := (owner.child.map key.toSite.token).toList ++ [key]
    let ty ← shapes.projectWith Token.text calls.byteFieldType? path.ty step
    path := path.append step ty
  return path

def PlaceBinding.spelling (b : PlaceBinding) : String :=
  b.items.foldl (fun path (i,fields) =>
    let position := match i with
      | .name t => t.text
      | .literal _ n => toString n
      | _ => "..."
    ".".intercalate ((path ++ "[" ++ position ++ "]") :: fields.map Token.text)) b.path

/-- Resolve the root and its type without reading an element. Aliases of
    a selected item inherit its fixed selectors, including in a closure. -/
def PlaceBinding.resolve (b : PlaceBinding) (calls : Callables) (shapes : RecordShapes)
    (types : Std.HashMap String String) (aliases : NamedPlaces) (base : String)
    (indices : List PlaceIndex) : Except String (List (Token × NamedPlace)) := do
  let mut path ← if let some prior := aliases[b.target.text]?.filter (·.projected) then do
      selectFields calls shapes prior b.fields
    else do
      let root :: fields := base.splitOn "." | throw "expected a typed place"
      let some ty := types[root]? | throw s!"unknown place '{b.target.operandName.text}'"
      let keys := locatedFields fields b.fields b.target.toSite
      match shapes.projectWith Token.text calls.byteFieldType? ty keys with
      | .ok ty => pure {ty,root,fields := keys : NamedPlace}
      | .error _ =>
        let .ok path := selectFields calls shapes {ty,root,fields := []} keys | throw s!"unknown field '{b.path}'"
        pure path
  for idx in indices, (position,fields) in b.items do
    let idx ← if position.bytePosition?.isSome then do
      unless ((calls.storageType? path.ty).bind Core.Ty.packedFormat?).any (!·.isPacket) do
        throw "expected a scalar packed layout for a byte address"
      pure idx.atByte
      else pure idx
    let elem ← match shapes.indexed? path.ty with
      | some (_,elem) => pure elem
      | none =>
        let some elem := (calls.storageType? path.ty).bind Callables.byteElement?
          | throw s!"expected indexed storage, found '{path.ty}'"
        pure elem
    path ← selectFields calls shapes {path with ty := elem,items := path.items ++ [(idx,[])]} fields
  -- The label selects a field at its declaration. An inherited operand binds at the input.
  let bind := fun (name : Token) =>
    let name := if b.target.role matches .forwarded then b.target.toSite.forwarded name.text else name
    (calls.workerToken name).placeKey
  match b.names with
  | .alias name => return [(bind name,path)]
  | .fields [] _ | .remaining _ =>
    if let some ("cell",elem) := shapes.indexed? path.ty then
      if (shapes.fields elem).isOk then path := cellPayload path elem
    let storage := (calls.storageType? path.ty).map (·.referent)
    let fields ← match (storage.bind Core.Ty.packedFormat?).bind calls.packet? with
      | some packet => pure <| packet.toList.map fun (key,f) =>
          (key,(Callables.ByteSelection.member f).spelling)
      | none => shapes.fields ((storage.map calls.spelling).getD path.ty)
    let bound := if let .remaining names := b.names then names else {}
    return fields.filterMap fun (field,ty) =>
      if bound.contains field then none else
        let key := b.target.toSite.forwarded field
        let name := if b.names matches .remaining _ then (calls.workerToken key).placeKey else key
        some (name,path.append [b.target.toSite.token field] ty)
  | .fields fields selector? =>
    fields.mapM fun (field,label) => do
      let .ok selected := selectFields calls shapes path [{label with text := field}] | throw s!"unknown field '{b.spelling}.{field}'"
      let t := if selector?.isSome then label else label.toSite.forwarded field
      return (bind t,selected)

end Vive.Surface.Frame
