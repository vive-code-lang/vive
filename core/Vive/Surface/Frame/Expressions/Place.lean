-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FieldProjection
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.InputEdits
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.PackedLayout

/-! Resolve addressable places and views. Index callbacks run in source order. -/

namespace Vive.Surface.Frame

def State.initialType (st : State) := st.calls.initialType st.signature st.path (st.types[·]?)

namespace Expressions

inductive ViewAccess where
  | load | store

def viewAccess (t : Token) (access : ViewAccess) : Compile (String × String) := do
  let root ← resolveOperand t
  let carrier := (← placeType root).bind (← get).calls.wordView?
  let op ← match access, carrier with
    | .load, some kind => pure (kind ++ ".load")
    | .store, some "owner" => pure "owner.store"
    | .store, some "bytes" => pure "bytes.store"
    | .store, _ => problem t "indexed writes require a mutable owner or byte view"
    | .load, _ => problem t "expected a byte or word view"
  return (root,op)

def placePath (e : Expr) : Option (Token × List String) :=
  match fieldPath e with
  | (.name n, fields) => if n.isColumn then none else some (n,fields)
  | _ => none

/-- The first cut takes its permissions from this lexical place. -/
def wireSource (e : Expr) : Expr :=
  go e e
where
  go (place : Expr) : Expr → Expr
    | .window parent .. => go parent parent
    | .field root _ => go place root
    | _ => place

structure Place where
  root : String
  fields : List String

def placeToken (t : Token) (arg : Expr) : Compile Token := do
  let some (base,fields) := placePath arg | problem t "expected an addressable place"
  return {base with text := ".".intercalate (base.text :: fields)}

def resolvePlace (t : Token) (arg : Expr) : Compile Place := do
  let path ← resolveOperand (← placeToken t arg)
  let parts := path.splitOn "."
  return ⟨parts.head!,parts.tail!⟩

def Place.borrowType (place : Place) (t : Token) : Compile String := do
  let some ty ← placeType place.root | problem t "expected a typed place"
  let element ← liftM <| (← get).shapes.project ty place.fields
  -- An origin annotates a slot. Embedding it in the referent would turn
  -- an invalid borrow into a malformed parent name before type checking.
  let base := unanchored element
  if place.fields.isEmpty && (← get).calls.reborrows base then return base
  return "ref<" ++ base ++ ">"

/-- A declared destination supplies the result type even when the record's
    definition lives in another module. Core checks access and loan origin. -/
def Place.borrow (p : Place) (t : Token) (dest : Option String) : Compile String := do
  let out ← match dest with
    | some dst => pure dst
    | none => freshSlot (← p.borrowType t)
  let through := (← placeType p.root).any (← get).calls.reborrows
  if p.fields.isEmpty && !through then emit t.toSite ["ref.local",out,p.root]
  else emit t.toSite (Core.FieldProjection.words out p.root p.fields (borrow := true))
  return out

/-- Resolve the source of a transfer. Moving a sole field consumes its
    wrapper, so no other fields need disposal. -/
def transfer (op : Token) (arg : Expr) : Compile (String × String × String) := do
  match arg with
  | .name n =>
    let src ← resolveOperand n
    return ("move",src,(← placeType src).getD "word")
  | .field _ field =>
    let ⟨src,path⟩ ← resolvePlace op arg
    let some ty ← placeType src | problem field "unknown record place"
    if path.isEmpty then return ("move",src,ty)
    let [member] := path | problem op "expected a place to move"
    let fields ← liftM <| (← get).shapes.fields ty
    unless fields.map (·.1) == [member] do
      problem field "use explicit destructuring for the other fields"
    return ("unpack",src,fields.head!.2)
  | _ => problem op "expected a place to move"

/-- Look up a scalar field without requiring storage properties like .len
    to appear in the nominal shape. -/
def fieldType? (e : Expr) : Compile (Option String) := do
  let some (base,fields) := placePath e | return none
  nameType (String.intercalate "." (base.text :: fields))

/-- A lexical place shadows an ordinary table name. A resolved
    member column always belongs to its original family. -/
def indexedTable? (base : Expr) : Compile (Option TableRead) := do
  let some (root,field) := tableBase? base | return none
  let place := (← nameType (catalogRoot root)).isSome
  let st ← get
  match st.calls.indexedTable? st.codes (fun k => st.tables[k]?) root field place with
  | .error msg => problem root msg
  | .ok none => return none
  | .ok (some item) =>
    if let some key := item.cache? then
      modify fun s => {s with tables := s.tables.insert key item.kind}
    return some item

structure IndexedStep where
  index : Expr
  kind : String
  elem : String
  fields : List String

structure IndexedPath where
  base : Expr
  steps : Array IndexedStep
  ty : String

partial def indexedPath? (e : Expr) : Compile (Option IndexedPath) := do
  let (item,fields) := fieldPath e
  let .index base _ index := item | return none
  let path ← if let some ty ← fieldType? base then pure {base,steps := #[],ty : IndexedPath}
    else do
      let some path ← indexedPath? base | return none
      pure path
  let shapes := (← get).shapes
  let some (kind,elem) := (← get).calls.indexedElement? shapes path.ty | return none
  unless path.steps.isEmpty || kind == "array" || residentStore kind do return none
  let some ty ← liftM (shapes.residentField? elem fields (← get).calls.byteProperty) | return none
  return some {path with steps := path.steps.push ⟨index,kind,elem,fields⟩,ty}

def cellFormat? (ty : Option String) : Compile (Option Core.PackedFormat) := do
  let some (.packedBytes _ fmt) := ty.bind (← get).calls.storageType? | return none
  return some fmt

def declaredByteType? (e : Expr) : Compile (Option Core.Ty) := do
  let calls := (← get).calls
  if let some ty ← fieldType? e then return calls.storageType? ty
  if ← readsByteColumn indexedTable? e then return some .bytes
  let some path ← indexedPath? e | return none
  return calls.storageType? path.ty

def packedMember? (base : Expr) (tag : Token) (source : Option String := none) :
    Compile (Option (Expr × Core.PackedField)) := do
  let calls := (← get).calls
  if !calls.layoutKey tag.text then return none
  let some (root,.member f) ← calls.byteField? declaredByteType? base tag.text source | return none
  return some (root,f)

/-- Offset members use the ordinary packed read or write at the declared
    byte position. The receiver stays in place until that access. -/
def fixedPacket? (e : Expr) : Compile (Option Expr) := do
  let .field base tag := e | return none
  let some (source,field) ← packedMember? base tag | return none
  let some offset := field.offset | return none
  let raw := Expr.field source {tag with text := field.format.spelling}
  return some (.index raw tag.toSite (Expr.literalAt tag.toSite offset).atByte)

/-- The raw extent includes any incomplete final field. Converting a
    projected descriptor to bytes exposes that exact extent. -/
def byteProjection? (e : Expr) (source : Option String := none) : Compile (Option (Expr × Core.Ty)) := do
  let (base,field,edit) ← match e with
    | .field base field => pure (base,field,false)
    | .unary {text := "edit",..} (.field base field) => pure (base,field,true)
    | _ => return none
  let some (root,role) ← (← get).calls.byteField? declaredByteType? base field.text source | return none
  return (role.view? edit).map (root,·)

def heldDescriptor? (e : Expr) : Compile (Option Core.Ty) := do
  if let some (src,ty) ← byteProjection? e then
    if ← readsByteColumn indexedTable? src then return some ty
  (← get).calls.heldDescriptor? declaredByteType? e

def byteExtent? (e : Expr) : Compile (Option (Expr × Core.Ty)) := do
  if ← readsByteColumn indexedTable? e then return some (e,.bytes)
  if e matches .window .. then return ← (← get).calls.byteReceiver? declaredByteType? e
  byteProjection? e

/-- Both a projection and a stored descriptor supply the same cell layout. -/
def indexedBytes? (source : Expr) : Compile (Option (Expr × Core.Ty)) := do
  if let some view ← byteExtent? source then return some view
  let some ty@(.packedBytes ..) := (← fieldType? source).bind (← get).calls.storageType? | return none
  return some (source,ty)

structure PackedIndex where
  source : Expr
  tag : Token
  layout : PackedLayout
  pos : Expr
  stride : Nat
  order? : Option Expr

def packedIndex? (base index : Expr) : Compile (Option PackedIndex) := do
  let byte := index.bytePosition?
  let access := fun src tag (fmt : PackedLayout) order? =>
    some {source := src,tag,layout := fmt,order?,pos := byte.getD index,
          stride := if byte.isSome then 1 else fmt.bytes : PackedIndex}
  if let some ordered := orderedField? base then
    let src := ((← byteProjection? ordered.source).map Prod.fst).getD ordered.source
    return access src ordered.tag ordered.layout (some ordered.order)
  let view ← indexedBytes? base
  let fmt := view.bind (·.2.packedFormat?)
  if byte.isSome && !fmt.any (!·.isPacket) then
    problem (index.site.token "@") "expected a scalar packed layout for a byte address"
  let some (src,_) := view | return none
  let scalar := (fmt.filter (!·.isPacket)).getD (.integer .u8)
  return access src (base.site.token scalar.spelling) (PackedLayout.ofFormat scalar) none

/-- A window on a fixed array selected from an object view lends
    the original field. Bare indexed edits use a resident snapshot. -/
structure ArrayWindow where
  path : IndexedPath
  elem : Core.Ty

def IndexedPath.arrayWindow? (path : IndexedPath) : Compile (Option ArrayWindow) := do
  unless path.steps[0]?.any (·.kind == "view") do return none
  let some (.array _ elem) := (← get).calls.storageType? path.ty | return none
  return some ⟨path,elem⟩

def arrayWindow? (e : Expr) : Compile (Option ArrayWindow) := do
  let arg := match e with | .unary { text := "edit", .. } a => a | _ => e
  let .window parent .. := arg | return none
  let some path ← indexedPath? parent | return none
  path.arrayWindow?

inductive IndexedAction where
  | read | write | project (mutable : Bool)

/-- Borrow each fixed array along the path, or a singleton for a final
    field. Core checks the enclosing representation before the projection. -/
def accessView (site : Site) (root target : String) (steps : Array IndexedStep)
    (index : Nat → Expr → Compile String) (access : IndexedAction) (value : String) : Compile Unit := do
  let write := access matches .write | .project true
  let mut place := root
  let mut idx := "0"
  let mut loans := []
  for h : i in [:steps.size] do
    let step := steps[i]
    idx ← index i step.index
    let next := steps[i+1]?
    let last := next.isNone && (access matches .project _)
    if last || next.isSome || !step.fields.isEmpty then
      let ty := (next.map (·.elem)).getD target
      let view ← if last then pure value else freshSlot ((if write then "mutview<" else "view<") ++ ty ++ ">")
      emit site (["view.project",view,place,idx] ++ step.fields ++ ["?"])
      if last then return
      loans := view :: loans
      place := view
      idx := "0"
  if write then emit site ["view.write",place,idx,value,"?"]
  else emit site ["view.read",value,place,idx,"?"]
  for loan in loans do emit site ["drop",loan]

def ArrayWindow.openView (window : ArrayWindow) (site : Site) (index : Expr → Compile String)
    (edit : Bool) (dest hint : Option String) : Compile String := do
  let target := ((← dest.mapM placeType).join <|> hint).bind (← get).calls.storageType?
  let mutable := edit || target.any Core.Ty.isExclusiveView
  let ty := if window.elem == .octet && target.any (·.isByteView) then
      (if mutable then Core.Ty.mutbytes else .bytes)
    else .view mutable window.elem
  if dest.isSome && target.any (·.byteCarrier != ty) then
    problem (site.token "[") s!"expected a {ty.spelling} window"
  let out ← dest.elim (freshSlot ty.spelling) pure
  let place ← resolvePlace (site.token "[") window.path.base
  captureUse place.root (if mutable then .edit else .read)
  accessView site (".".intercalate (place.root :: place.fields)) window.elem.spelling window.path.steps
    (fun _ i => index i) (.project mutable) out
  return out

/-- A child can only lend from the initialized range of its own window. -/
def childView (site : Site) (root elem : String) (dest : Option String := none) : Compile String := do
  let view ← dest.elim (freshSlot ("slice<" ++ elem ++ ">")) pure
  emit site ["slice.view",view,root,"?"]
  return view

private def borrowIndexed (site : Site) (kind elem root idx : String)
    (dest : Option String := none) : Compile String := do
  let cell ← match dest with | some dst => pure dst | none => freshSlot ("ref<" ++ elem ++ ">")
  if kind == "mutslice" then
    let view ← childView site root elem
    emit site ["slice.get",cell,view,idx,"?"]
  else emit site [residentBorrow kind,cell,root,idx,"?"]
  return cell

/-- Follow addressed elements once. A snapshot releases the loans in reverse
    order. A call keeps the final place borrowed through its last use. -/
def residentPlace (e : Expr) (path : IndexedPath) (index : Expr → Compile String)
    (dest : Option String := none) : Compile (Place × List String) := do
  let site := e.site
  let base ← resolvePlace (site.token "[") path.base
  captureUse base.root .read
  let mut place := base
  let mut loans := []
  for h : i in [:path.steps.size] do
    let step := path.steps[i]
    let mut parent := place.root
    if !place.fields.isEmpty then
      parent ← freshSlot (← place.borrowType (site.token "["))
      emit site (Core.FieldProjection.words parent place.root place.fields (borrow := true))
      loans := parent :: loans
    let target := if i+1 == path.steps.size && step.fields.isEmpty then dest else none
    let cell ← borrowIndexed site step.kind step.elem parent (← index step.index) target
    loans := cell :: loans
    place := ⟨cell,step.fields⟩
  return (place,loans)

def readIndexed (site : Site) (kind elem root idx out : String) (borrowed := false) : Compile Unit := do
  match (← get).calls.elementKind kind elem with
  | .view => emit site ["view.read",out,root,idx,"?"]
  | .descriptor => emit site ["slice.get",out,root,idx,"?"]
  | .resident =>
    let cell ← borrowIndexed site kind elem root idx
    emit site ["dup",out,cell]
    emit site ["drop",cell]
    if borrowed then emit site ["drop",root]

def borrowedPath? (t : Token) (e : Expr) : Compile (Option IndexedPath) := do
  let some path ← indexedPath? e | return none
  let calls := (← get).calls
  if path.steps[0]?.any (fun s => calls.elementKind s.kind s.elem != .resident) then
    problem t "expected an addressable resident"
  return some path

def sharedSequence? (e : Expr) (formal : String) (index : Expr → Compile String)
    (selected : Option IndexedPath := none) : Compile (Option String) := do
  unless (e matches .field .. | .index ..) &&
      ((← get).calls.storageType? formal).any (fun dst => dst.byteCarrier matches .bytes | .view false _ | .slice _) do
    return none
  let sequence := (← get).calls.viewStorage
  if (placePath e).isSome then
    let place ← resolvePlace (e.site.token "") e
    let path := String.intercalate "." (place.root :: place.fields)
    unless (← placeType path).any sequence do return none
    captureUse place.root .read
    return some path
  let some path ← selected.elim (indexedPath? e) (pure ∘ some) | return none
  -- Granting an implicit loan changes what other arguments may edit.
  -- Keep the lexical boundary even when a value read could avoid a copy.
  unless sequence path.ty && !path.steps[0]?.any (·.kind == "view") &&
      !(path.steps.extract 1 path.steps.size).any (mayEdit ·.index) do return none
  let (place,_) ← residentPlace e path index
  return some (String.intercalate "." (place.root :: place.fields))

def wholeOctets (src : Expr) (site : Site) (ty : Core.Ty) : Expr :=
  let count := match ty.referent with
    | .array count _ => if (placePath src).isNone then .name (site.token "..") else .literalAt site count
    | _ => .field src (site.token "len")
  Expr.window src site (.literalAt site 0) count

end Expressions

end Vive.Surface.Frame
