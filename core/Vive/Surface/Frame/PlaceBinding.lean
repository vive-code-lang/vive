-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope
import Vive.Surface.Frame.PackedLayout
import Vive.Surface.Frame.InputEdits

/-! Capture coordinates and resolve a named place through records,
    indexed storage and packed views. -/
namespace Vive.Surface.Frame

/-- Collection traversal has a stable counter even if the body edits
    its named ordinal. Use that counter as the captured place index. -/
def PlaceBinding.element (root : Token) (fields : List String) (item : Token) : PlaceBinding :=
  {target := root, path := ".".intercalate (root.text :: fields), names := .alias item, items := [(.name item,[])]}

def Callables.residentType? (calls : Callables) (ty : String) : Option String := do
  match ← calls.storageType? ty with
  | .array _ elem | .buf elem | .slots elem | .cell elem | .view true elem | .named "mutslice" [elem] =>
    return elem.spelling
  | _ => none

abbrev PlaceIndices := Std.TreeMap String PlaceIndex

/-- Header selection precedes lexical resolution. Resolve a named
    coordinate with the same aliases available to a local expression. -/
def placeCoordinate (c : Cursor) : Expr → Expr
  | .name t => c.placeExpr t
  | e => e

/-- Sibling bindings share a snapshot of each named coordinate until
    another expression can edit the word. -/
def PlaceBinding.capture [Monad m] (b : PlaceBinding) (seen : PlaceIndices)
    (physical : String → String) (save : Expr → m PlaceIndex) : m (List PlaceIndex × PlaceIndices) := do
  let mut seen := seen
  let mut indices := #[]
  for (position,_) in b.items do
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

private def PlaceBinding.spelling (b : PlaceBinding) : String :=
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
    (indices : List PlaceIndex) (cells : Option Core.PackedFormat := none) : Except String (List (Token × NamedPlace)) := do
  let mut path ← if let some prior := aliases[b.target.text]?.filter (!·.items.isEmpty) then do
      selectFields calls shapes prior (b.path.splitOn ".").tail!
    else do
      let root :: fields := base.splitOn "." | throw "expected a typed place"
      let some ty := types[root]? | throw s!"unknown place '{b.target.text}'"
      match shapes.projectWith (placeLayout? calls) ty fields with
      | .ok ty => pure (⟨ty,root,fields,[]⟩ : NamedPlace)
      | .error _ =>
        let .ok path := selectFields calls shapes ⟨ty,root,[],[]⟩ fields | throw s!"unknown field '{b.path}'"
        pure path
  if let some fmt := cells then
    let ty := (Core.Ty.packedBytes false fmt).spelling
    path := path.append [ty] ty
  for idx in indices, (_,fields) in b.items do
    let elem ← match shapes.indexed? path.ty with
      | some (_,elem) => pure elem
      | none =>
        let some ty := (calls.storageType? path.ty).filter Core.Ty.isByteView
          | throw s!"expected indexed storage, found '{path.ty}'"
        pure (ty.packedFormat?.elim "word" fun fmt => (PackedLayout.ofFormat fmt).valueType)
    path ← selectFields calls shapes {path with ty := elem,items := path.items ++ [(idx,[])]} fields
  match b.names with
  | .alias name => return [(name,path)]
  | .fields [] | .remaining _ =>
    if let some ("cell",elem) := shapes.indexed? path.ty then
      if (shapes.fields elem).isOk then path := cellPayload path elem
    let record := ((calls.storageType? path.ty).map (·.referent.spelling)).getD path.ty
    let bound := if let .remaining names := b.names then names else {}
    return (← shapes.fields record).filterMap fun (field,ty) =>
      if bound.contains field then none else some (b.target.toSite.token field,path.append [field] ty)
  | .fields fields =>
    fields.mapM fun field => do
      let .ok selected := selectFields calls shapes path [field] | throw s!"unknown field '{b.spelling}.{field}'"
      return (b.target.toSite.token field,selected)

/-- The resident has no named actual. Use the store's element type to
    infer a generic output just as a regular input type would. -/
def Callables.residentEvidence (calls : Callables) (callee : Callable)
    (store : Option String) : Array (Source.Formal × String) := Id.run do
  let some ty := store | return #[]
  if callee.typeParams.isEmpty then return #[]
  let some resident := callee.frame.formals.head? | return #[]
  let some elem := calls.residentType? ty | return #[]
  return #[(resident,elem)]

end Vive.Surface.Frame
