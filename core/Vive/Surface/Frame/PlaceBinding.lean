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
def PlaceBinding.element (root : Token) (fields : List String) (item : Token) : PlaceBinding :=
  {target := root, path := ".".intercalate (root.text :: fields), names := .alias item, items := [(.name item,[])]}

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

private def placeLayout? (calls : Callables) (ty key : String) : Option String := do
  guard (calls.byteProperty key)
  let source ← calls.storageType? ty
  let role ← calls.byteSelection? source key
  return (← role.view? false).spelling

private def cellPayload (p : NamedPlace) (ty : String) : NamedPlace :=
  {p with ty, items := p.items ++ [(.literal 0,[])]}

private def selectFields (calls : Callables) (shapes : RecordShapes) (start : NamedPlace)
    (written : List String) : Except String NamedPlace := do
  let mut path := start
  for name in written do
    if let some elem := shapes.payload? path.ty (.field name) then
      path := cellPayload path elem
    let step := (shapes.selected? path.ty name).toList ++ [name]
    let ty ← shapes.projectWith (placeLayout? calls) path.ty step
    path := path.append step ty
  return path

def PlaceBinding.spelling (b : PlaceBinding) : String :=
  b.items.foldl (fun path (i,fields) =>
    let position := match i with
      | .name t => t.text
      | .literal _ n => toString n
      | _ => "..."
    ".".intercalate ((path ++ "[" ++ position ++ "]") :: fields)) b.path

/-- Resolve the root and its type without reading an element. Aliases of
    a selected item inherit its fixed selectors, including in a closure. -/
def PlaceBinding.resolve (b : PlaceBinding) (calls : Callables) (shapes : RecordShapes)
    (types : Std.HashMap String String) (aliases : NamedPlaces) (base : String)
    (indices : List PlaceIndex) : Except String (List (Token × NamedPlace)) := do
  let mut path ← if let some prior := aliases[b.target.text]?.filter (!·.items.isEmpty) then do
      selectFields calls shapes prior (b.path.splitOn ".").tail!
    else do
      let root :: fields := base.splitOn "." | throw "expected a typed place"
      let some ty := types[root]? | throw s!"unknown place '{b.target.operandName.text}'"
      match shapes.projectWith (placeLayout? calls) ty fields with
      | .ok ty => pure (⟨ty,root,fields,[]⟩ : NamedPlace)
      | .error _ =>
        let .ok path := selectFields calls shapes ⟨ty,root,[],[]⟩ fields | throw s!"unknown field '{b.path}'"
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
  match b.names with
  | .alias name => return [(name,path)]
  | .fields [] _ | .remaining _ =>
    if let some ("cell",elem) := shapes.indexed? path.ty then
      if (shapes.fields elem).isOk then path := cellPayload path elem
    let spelling (ty : Core.Ty) :=
      if calls.parameters.isEmpty then ty.referent.spelling else
        ty.referent.spell {nominal := fun n => if calls.parameters.contains n then Core.TypeExpr.nominalPrefix ++ n else n}
    let record := ((calls.storageType? path.ty).map spelling).getD path.ty
    let bound := if let .remaining names := b.names then names else {}
    return (← shapes.fields record).filterMap fun (field,ty) =>
      if bound.contains field then none else some (b.target.toSite.forwarded field,path.append [field] ty)
  | .fields fields selector? =>
    fields.mapM fun (field,label) => do
      let .ok selected := selectFields calls shapes path [field] | throw s!"unknown field '{b.spelling}.{field}'"
      return (if selector?.isSome then label else label.toSite.forwarded field,selected)

end Vive.Surface.Frame
