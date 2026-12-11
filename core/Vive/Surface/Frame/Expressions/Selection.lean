-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FieldProjection
import Vive.Surface.Frame.ByteTable
import Vive.Surface.Frame.CodeNames
import Vive.Surface.Frame.Expressions.Evaluator

/-! Read windows, indexed values, packed bytes and projected fields. -/

namespace Vive.Surface.Frame.Expressions

/-- A dynamic endian selector lowers both cases to ordinary Core layouts.
    Index, value, and selector terms are each evaluated once. -/
def endianAccess (site : Site) (width endian : String)
    (access : String → Compile Unit) : Compile Unit := do
  let little := width ++ "le"
  let big := width ++ "be"
  let .ok _ := Core.ByteLayout.parse little | problem (site.token width) "unknown packed layout"
  if let some value := endian.toNat? then return ← access (if value == 0 then little else big)
  let other ← freshLabel
  let done_ ← freshLabel
  emit site ["eq",endian,"0","else",other]
  access little
  jump site done_
  mark site other
  access big
  mark site done_

private def Evaluator.rowReceiver? (eval : Evaluator) : Expr → Compile (Option Expr) :=
  ByteTable.selectRow? fun row => do
    let some step := (← indexedPath? row).bind (·.steps.back?) | return none
    unless (← get).calls.elementKind step.kind step.elem == .descriptor do return none
    return some (← eval.value row)

/-- Borrow an octet sequence once for a packed access. A selected
    window must fit before the relative offset is evaluated. -/
def Evaluator.withPackedView (eval : Evaluator) (base : Expr) (editing : Bool)
    (access : String → String → Compile Unit) : Compile Unit := do
  let base := ((← byteProjection? base).map Prod.fst).getD base
  let src := wireSource base
  let projection ← byteProjection? src
  let src := (projection.map Prod.fst).getD src
  let site := base.site
  let name := site.token "["
  let root? ← (placePath src).mapM fun (n,fields) => do
    let place := {n with text := ".".intercalate (n.text :: fields)}
    if editing then writablePlace place else resolve place.text
  let some ty ← declaredByteType? src | problem name "unknown packed field source"
  let held := (base matches .window ..) || (← readsByteColumn indexedTable? src)
  unless root?.isSome || (ty matches .array _ .octet) || held && ty == .bytes do
    problem name "packed fields require an array of u8"
  unless Callables.byteStorage ty do
    problem name "packed fields require a contiguous sequence of u8"
  if editing && ty.isLoan && !ty.isExclusiveView then
    problem name s!"'{root?.getD name.text}' is shared. A packed write needs editable storage."
  let (carrier,op) := Callables.packedCarrier (if projection.isSome || root?.isNone then .bytes else ty) editing
  if !held && Callables.directPacked ty then
    if let some root := root? then return ← access root op
  let range := if held then base else wholeOctets src site ty
  let window ← freshSlot carrier
  discard <| eval.value (if editing then .unary (site.token "edit") range else range) (some window)
  access window op
  emit site ["drop",window]

/-- A fixed array is a value. As with nested element reads, retain that
    value when evaluating the subscript can replace the selected row. -/
private def Evaluator.withPackedRead (eval : Evaluator) (base index : Expr)
    (access : String → String → Compile Unit) : Compile Unit := do
  let source := ((← byteProjection? base).map Prod.fst).getD base
  if let some ty@(.array _ .octet) ← declaredByteType? source then
    if ← editsStorage false source index then
      let snapshot ← eval.value source (some (← freshSlot ty.spelling))
      eval.withPackedView (.name (base.site.token snapshot)) false access
      emit base.site ["clear",snapshot]
      return
  eval.withPackedView source false access

private def Evaluator.readPath (eval : Evaluator) (e : Expr) (path : IndexedPath) (dest : Option String) : Compile String := do
  let out ← match dest with | some d => pure d | none => freshSlot path.ty
  -- Each loan checks its outer coordinate before the next index runs.
  -- Copy the parent only if a later index could replace its storage.
  if (← lastInputEdit path.steps IndexedStep.index (editsStorage true e)) == 0 then
    if path.steps[0]?.any (·.kind == "view") then
      let place ← resolvePlace (e.site.token "[") path.base
      let root := String.intercalate "." (place.root :: place.fields)
      accessView e.site root path.ty path.steps (fun _ idx => eval.coordinateInput idx) .read out
    else
      let (place,loans) ← residentPlace e path eval.coordinateInput
      if place.fields.isEmpty then emit e.site ["dup",out,place.root]
      else emit e.site (Core.FieldProjection.words out place.root place.fields)
      for loan in loans do emit e.site ["drop",loan]
  else
    let (item,fields) := fieldPath e
    if fields.isEmpty then
      let .index base s idx := item | problem (e.site.token "[") "expected indexed place"
      let row ← eval.word base
      readIndexed s "array" path.ty row (← eval.coordinateInput idx) out
      emit s ["clear",row]
    else
      let row ← eval.word item
      emit e.site (Core.FieldProjection.words out row fields)
      emit e.site ["clear",row]
  return out

/-- Rebuild nested cuts inside out. Bind each intermediate descriptor
    at its own cut, before evaluating the next pair of coordinates. -/
private def bindCuts (bind_ : Expr → Compile Expr) : Expr → Compile Expr
  | .field base key => return .field (← bindCuts bind_ base) key
  | .window parent site first count => do
    let base ← if clipped parent then bind_ (← bindCuts bind_ parent) else pure parent
    return .window base site first count
  | e => pure e

private def Evaluator.cutSource (eval : Evaluator) (parent : Expr) (edit : Bool) (target : Option String := none) : Compile Expr := do
  if (← heldDescriptor? parent).isSome then return .name (parent.site.token (← eval.valuePlace parent))
  unless clipped parent do return parent
  let edit := edit || (target.bind (← get).calls.storageType?).any Core.Ty.isExclusiveView
  let bind_ := fun (p : Expr) => do
    let src ← eval.value (if edit then .unary (p.site.token "edit") p else p)
    pure (Expr.name (p.site.token src))
  bind_ (← bindCuts bind_ parent)

def Evaluator.readByteView (eval : Evaluator) (e base : Expr) (ty : Core.Ty)
    (dest expected : Option String) : Compile String := do
  if let some given := ((← dest.mapM placeType).join <|> expected).bind (← get).calls.storageType? then
    if given.isByteView && (given.packedFormat? != ty.packedFormat? || (given.isExclusiveView && !ty.isExclusiveView)) then
      problem (e.site.token "") s!"expected {given.spelling}, found {ty.spelling}"
  let base ← match base with
    | .window parent site first n => pure (.window (← eval.cutSource parent ty.isExclusiveView) site first n)
    | _ => pure ((← eval.rowReceiver? base).getD base)
  let dst ← dest.elim (freshSlot ty.spelling) pure
  if ← readsByteColumn indexedTable? base then return ← eval.value base (some dst)
  -- The written range keeps its parent's units. Its destination
  -- can carry the selected layout without a second reborrow.
  let mut input := base
  if let .window parent .. := base then
    let source ← fieldType? (((← byteProjection? parent).map Prod.fst).getD parent)
    let range := if ty.isExclusiveView then Expr.unary (e.site.token "edit") base else base
    let some raw := (← get).calls.rawBridge? source ty
      | return ← eval.value range (some dst)
    let tmp ← eval.value range (some (← freshSlot raw.spelling))
    input := .name (base.site.token tmp)
  if let some raw := (← declaredByteType? input).filter Callables.octetSequence then
    return ← eval.value (wholeOctets input e.site raw) (some dst)
  let count ← freshWord
  eval.withPackedView input ty.isExclusiveView fun owner _ => do
    emit e.site ["bytes.len",count,owner]
    let mut src := owner
    if let some raw := (← get).calls.rawBridge? (← placeType owner) ty then
      src ← freshSlot raw.spelling
      emit e.site ["bytes.window",src,owner,"0",count,"?"]
    emit e.site ["bytes.window",dst,src,"0",count,"?"]
  return dst

def Evaluator.readWindow (eval : Evaluator) (e parent : Expr) (site : Site)
    (first count : Expr) (dest expected : Option String) : Compile String := do
  let token := site.token "["
  unless (← get).cursor.logicalFrame do problem token "expected a window with offset and count"
  let target ← dest.elim (pure none) placeType
  if let some w ← arrayWindow? e then
    return ← w.openView site eval.coordinateInput (e matches .unary ..) dest expected
  let parent ← eval.cutSource parent (e matches .unary ..) target
  let some (op,ty) := (← get).calls.window? (← bindingType parent) (e matches .unary ..) target
    | problem token "expected a contiguous sequence and compatible window access"
  let input := ((← byteProjection? parent).map Prod.fst).getD parent
  let src ← if let some path ← sharedSequence? input ty eval.coordinateInput then pure path else do
    let place ← resolvePlace token input
    pure (".".intercalate (place.root :: place.fields))
  let storage ← declaredByteType? input
  let op := Callables.projectedWindow storage op
  let width := windowCount parent src count
  let stride := (← cellFormat? (some ty)).elim 1 (·.layout.bytes)
  let (a,n,_) ← Observe.group (windowBounds eval.coordinateInput first width false {} stride)
  let dst ← dest.elim (freshSlot ty) pure
  if Callables.needsSlice storage ((← placeType dst).bind (← get).calls.storageType?) then
    let tmp ← freshSlot "slice<u8>"
    emit site ["slice.open",tmp,src,a,n,"?"]
    emit site [op,dst,tmp,"0",n,"?"]
  else emit site [op,dst,src,a,n,"?"]
  return dst

def Evaluator.readField (eval : Evaluator) (e base : Expr) (field : Token)
    (dest : Option String) : Compile String := do
  match byteLiteralProperty? base field.text with
  | .error why => problem (base.site.token "") why
  | .ok (some n) => return ← assignSlot field.toSite dest (toString n)
  | .ok none => pure ()
  if let some path ← indexedPath? e then return ← eval.readPath e path dest
  if let some part := EncodingPart.ofName? field.text then
    let inferred ← bindingType base
    if (← encodingType? inferred).isSome then
      -- A call resolves its actual result type from the live inputs.
      let x ← eval.value base
      let some src ← encodingType? ((← placeType x).getD inferred) | problem field "expected a numeric encoding"
      return ← scalarProjection field part src x dest
  if let some row ← eval.rowReceiver? base then return ← eval.value (.field row field) dest
  if descriptorField field.text && (← indexedPath? base).isSome then
    let src ← eval.value (.unary {field with text := "&"} base)
    let out ← resultPlace dest
    emit field.toSite (Core.FieldProjection.words out src [field.text])
    emit field.toSite ["drop",src]
    return out
  if field.text == "stride" then
    if let some (input,ty) ← byteExtent? base then
      let stride := ty.packedFormat?.elim 1 (·.layout.bytes)
      let out ← resultPlace dest
      eval.withPackedView input false fun _ _ => emit field.toSite ["set",out,toString stride]
      return out
  if field.text == "len" then
    if let some (input,ty) ← byteExtent? base then
      let raw ← freshWord
      if (placePath input).isSome && (← declaredByteType? input).any Callables.octetSequence then
        discard <| eval.value (.field input field) (some raw)
      else eval.withPackedView input false fun root op => emit field.toSite [Callables.lengthOp op,raw,root]
      if let some fmt := ty.packedFormat? then
        return ← arithmetic (field.toSite.token "/") raw (toString fmt.layout.bytes) dest
      return ← assignSlot field.toSite dest raw
    if let some (_,fmt) ← cellLayout? base then
      let raw ← freshWord
      eval.withPackedView base false fun root _ => emit field.toSite ["bytes.len",raw,root]
      return ← arithmetic (field.toSite.token "/") raw (toString fmt.bytes) dest
    if let .name n := base then
      if (← nameType n.text).isNone then
        let codes := (← get).codes
        if let some group := codes.group? n.text then
          return ← assignSlot field.toSite dest (toString group.members.size)
        if let some reason := codes.ambiguity? n.text then problem n reason
  let place ← resolvePlace field base
  if !(← get).projections.isEmpty then
    let path := ".".intercalate (place.root :: place.fields ++ [field.text])
    if let some opened := (← get).projections[path]? then
      return ← assignSlot field.toSite dest opened
  let r ← match dest with | some name => pure name | none => freshSlot (← bindingType e)
  if !place.fields.isEmpty && descriptorField field.text then
    -- A declared field remains readable after a sibling has moved.
    if (← fieldType? e).isNone then
      let view ← freshSlot (← place.borrowType field)
      emit field.toSite (Core.FieldProjection.words view place.root place.fields (borrow := true))
      emit field.toSite (Core.FieldProjection.words r view [field.text])
      emit field.toSite ["drop",view]
      return r
  emit field.toSite (Core.FieldProjection.words r place.root (place.fields ++ [field.text]))
  return r

def Evaluator.readIndex (eval : Evaluator) (e base : Expr) (s : Site) (idx : Expr)
    (dest : Option String) : Compile String := do
  if let some ty ← fieldType? base then
    if let some (kind,elem) := (← get).shapes.indexed? ty then
      let place ← resolvePlace (s.token "[") base
      let root ← if place.fields.isEmpty then pure place.root else place.borrow (s.token "[") none
      let out ← match dest with | some d => pure d | none => freshSlot elem
      readIndexed s kind elem root (← eval.coordinateInput idx) out (root != place.root)
      return out
  if let some path ← indexedPath? e then return ← eval.readPath e path dest
  if let some ⟨t,kind,_⟩ ← indexedTable? base then
    if let .bytes col := kind then
      return ← byteCell t s col (← eval.coordinateInput idx) dest
    let r ← if kind matches .floating _ then freshWord else resultPlace dest
    let index ← eval.coordinateInput idx
    -- An out-of-range lookup preserves the index. Other destinations publish on success.
    if index == r then emit s ["call",t.text,r,"?"]
    else emit s ["call",t.text,index,"=>",r,"?"]
    if let .floating p := kind then
      let out ← freshSlot p.spelling
      emit s (["fp.from_bits",out,r] ++ if p == .binary32 then ["?"] else [])
      return ← assignSlot s dest out
    return r
  if let some row ← eval.rowReceiver? base then return ← eval.value (.index row s idx) dest
  if let some (src,.bytes) ← byteExtent? base then
    let r ← resultPlace dest
    eval.withPackedRead src idx fun root op => do
      emit s [op,r,root,← eval.coordinateInput idx,"u8","?"]
    return r
  if let some (_,fmt) ← cellLayout? base then
    return ← packedRead s fmt.precision dest fun r =>
      eval.withPackedRead base idx fun root op => do
        let offset ← cellOffset s fmt.bytes (← eval.coordinateInput idx)
        emit s [op,r,root,offset,fmt.raw,"?"]
  let layout := PackedLayout.access? base
  return ← packedRead s (layout.bind (·.precision)) dest fun r => do
    match base with
    | .name t =>
      let (root,op) ← viewAccess t .load
      emit s [op,r,root,← eval.coordinateInput idx,"?"]
    | .field input format =>
      let some fmt := layout | problem format "unknown byte layout"
      eval.withPackedRead input idx fun root op => do
        emit s [op,r,root,← eval.coordinateInput idx,fmt.raw,"?"]
    | .call t #[order] =>
      let [name,_] := t.text.splitOn "." | problem t "expected view.layout(endian)"
      let some fmt := layout | problem t "unknown packed layout"
      eval.withPackedView (.name {t with text := name}) false fun root op => do
        let (endian,index) ← Observe.group do
          let endian ← holdBefore order (← eval.wordInput order) idx
          return (endian,← eval.coordinateInput idx)
        endianAccess s fmt.raw endian fun name => emit s [op,r,root,index,name,"?"]
    | _ => problem (s.token "[") "expected a named view"

end Vive.Surface.Frame.Expressions
