-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FieldProjection
import Vive.Surface.Frame.ByteTable
import Vive.Surface.Frame.CodeNames
import Vive.Surface.Frame.Expressions.Evaluator

/-! Read windows, indexed values, packed bytes and projected fields. -/

namespace Vive.Surface.Frame.Expressions

/-- A dynamic endian selector lowers both cases to ordinary Core layouts.
    Index, value, and selector terms are each evaluated once. -/
def endianAccess (site : Site) (format : Core.PackedFormat) (endian : String)
    (access : String → Compile Unit) : Compile Unit := do
  let (little,big) := endianNames format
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
    (access : String → String → Compile Unit) (cell? : Option PackedIndex := none) : Compile Unit := do
  let base := ((← byteProjection? base).map Prod.fst).getD base
  let cut := base matches .window ..
  let src := if cut then wireSource base else base
  let projection ← if cut then byteProjection? src else pure none
  let src := (projection.map Prod.fst).getD src
  let site := base.site
  let name := site.token "["
  let declared ← declaredByteType? src
  -- A fixed array is a value. As with nested element reads, retain that
  -- value when evaluating the subscript can replace the selected row.
  let mut saved? := none
  if let (some p,some ty@(.array _ .octet)) := (cell?,declared) then
    if !cut && ((← editsStorage false src p.pos) || (← p.order?.elim (pure false) (editsStorage false src ∘ Prod.snd))) then
      saved? := some (← eval.value src (some (← freshSlot ty.spelling)))
  let src := saved?.elim src (Expr.name ∘ site.token)
  let root? ← (placePath src).mapM fun (n,fields) => do
    let place := {n with text := ".".intercalate (n.text :: fields)}
    if editing then writablePlace place else resolveOperand place
  let some ty := declared | problem name "unknown packed field source"
  let held := cut || (← readsByteColumn indexedTable? src)
  unless root?.isSome || (ty matches .array _ .octet) || held && ty == .bytes do
    problem name "packed fields require an array of u8"
  unless Callables.byteStorage ty do
    problem name "packed fields require a contiguous sequence of u8"
  if editing && ty.isLoan && !ty.isExclusiveView then
    problem name s!"'{root?.getD name.text}' is shared. A packed write needs editable storage."
  let bytes := root?.isNone || projection.isSome || (cut && projectedCut base)
  let (carrier,op) := Callables.packedCarrier (if bytes then .bytes else ty) editing
  if !held && Callables.directPacked ty then
    if let some root := root? then return ← access root op
  let range := if held then base else wholeOctets src site ty editing
  let window ← freshSlot carrier
  discard <| eval.value (if editing then .unary (site.token "edit") range else range) (some window)
  access window op
  emit site ["drop",window]
  for slot in saved? do emit site ["clear",slot]
where
  /-- A layout between cuts produces bytes even when the first cut borrowed a slice. -/
  projectedCut : Expr → Bool
    | .window parent .. => projectedCut parent
    | parent => clipped parent

def Evaluator.borrow (eval : Evaluator) (op : Token) (e : Expr) (dest : Option String)
    (known : Option IndexedPath := none) : Compile String := do
  if let some path ← borrowedPath? op e known then
    let (p,_) ← residentPlace e path eval.coordinateInput dest
    if p.fields.isEmpty then return p.root
    return ← p.borrow op dest
  (← resolvePlace op e).borrow op dest

private def Evaluator.lendCell? (eval : Evaluator) (e : Expr) (dest : Option String)
    (src : String) (view : Bool) (path? : Option IndexedPath := none) : Compile (Option String) := do
  if src == "word" || dest.isNone then return none
  match (← get).calls.indexedLoan? (← dest.bindM placeType) src view with
  | none => return none
  | some .view =>
    let path ← path?.elim (indexedPath? e) (pure ∘ some)
    let some w ← path.bindM IndexedPath.arrayWindow? | return none
    return some (← w.openView e.site eval.coordinateInput false dest none)
  | some .descriptor => return some (← assignSlot e.site dest (← eval.value e))
  | some .resident =>
    let loan ← eval.borrow (e.site.token "&") e none path?
    return some (← assignSlot e.site dest loan)

private def Evaluator.readPath (eval : Evaluator) (e : Expr) (path : IndexedPath) (dest : Option String) : Compile String := do
  let view := path.steps[0]?.any (·.kind == "view")
  if let some loan ← eval.lendCell? e dest path.ty view (some path) then return loan
  let out ← match dest with | some d => pure d | none => freshSlot path.ty
  -- Each loan checks its outer coordinate before the next index runs.
  -- Copy the parent only if a later index could replace its storage.
  if (← lastInputEdit path.steps IndexedStep.index (editsStorage true e)) == 0 then
    if view then
      let place ← path.receiver e.site
      accessView e.site place.path path.ty path.steps (fun _ step => eval.coordinateInput step.index) .read out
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

/-- Bind each intermediate window before the next cut. Selectors
    between cuts retain their order and use the preceding window. -/
private def Evaluator.cutSource (eval : Evaluator) (parent : Expr) (edit : Bool) (target : Option String := none) : Compile Expr := do
  unless clipped parent || (← heldDescriptor? parent).isSome do return parent
  let edit := edit || (target.bind (← get).calls.storageType?).any Core.Ty.isExclusiveView
  let bind_ := fun (p : Expr) => do
    let src ← eval.valuePlace (if edit then .unary (p.site.token "edit") p else p)
    pure (Expr.name (p.site.token src))
  let (first,cuts) := path parent parent []
  cuts.foldlM (fun src cut => bind_ (cut src)) (← bind_ first)
where
  path (whole e : Expr) (cuts : List (Expr → Expr)) : Expr × List (Expr → Expr) :=
    match e with
    | .field base _ => path whole base cuts
    | .window base site i n =>
      if clipped base then
        let keys := (whole.members id).2
        let cut := fun src => keys.foldl Expr.field (.window src site i n)
        path base base (cut :: cuts)
      else (whole,cuts)
    | _ => (whole,cuts)

def Evaluator.readWindow (eval : Evaluator) (e parent : Expr) (site : Site)
    (first count : Expr) (dest expected : Option String) (layout : Option Core.Ty := none) : Compile String := do
  let token := site.token "["
  let target ← dest.elim (pure none) placeType
  let mut parent := parent
  if let some w ← arrayWindow? e then
    if Callables.entireWindow first count then return ← w.openView site eval.coordinateInput (e matches .unary ..) dest expected
    let src ← w.openView site eval.coordinateInput (e matches .unary ..) none (target <|> expected)
    parent := .name (site.token src)
  parent ← eval.cutSource parent (e matches .unary ..) target
  let from_ ← bindingType parent
  let calls := (← get).calls
  let requested := target.bind calls.storageType?
  if !(e matches .unary ..) && (requested matches some (.slice _)) &&
      Callables.entireWindow first count && parent.isIndexed then
    if let some loan ← eval.lendCell? parent dest from_ false then return loan
  let some source := calls.storageType? from_ | invalidWindow site from_
  let some (op,window) := Callables.typedWindow? source (e matches .unary ..) requested layout
    | if Callables.keepsCutLayout (layout.getD source) requested then invalidWindow site from_
      else problem token "A packed cut keeps its layout. Append .bytes to the cut to select a different packed layout."
  let ty := calls.spelling window
  let receive := dest.elim (freshSlot ty) pure
  let projection ← byteProjection? parent
  let input := (projection.map Prod.fst).getD parent
  let src ← if let some path ← sharedSequence? input (·.storageType? ty) eval.coordinateInput (window := true) then pure path
    else Place.path <$> resolvePlace token input
  if window.isExclusiveView then captureUse src .edit
  let storage ← if projection.isSome then declaredByteType? input else pure (some source)
  let op := Callables.projectedWindow storage op
  let child := storage.bind Core.ExclusiveSlices.element?
  if let some elem := child then
    if op == "slice.open" && Callables.entireWindow first count then
      return ← childView site src elem.spelling (some (← receive))
  let stride := window.packedFormat?.elim 1 (·.layout.bytes)
  if Callables.wholeCut parent first count source (requested.getD window) stride then
    let dst ← receive
    if parent matches .field .. then return ← eval.value parent (some dst)
    emit site ["borrow.place",dst,src]
    return dst
  let width := windowCount parent src count
  let (a,n,_) ← Observe.group (windowBounds eval.coordinateInput first width false {} stride)
  let dst ← receive
  let src ← child.elim (pure src) fun elem => childView site src elem.spelling
  if projection.isSome || layout.isSome then
    if let some raw := calls.rawBridge? (← placeType src) (requested.getD window) then
      let cut ← freshSlot raw.spelling
      emit site [op,cut,src,a,n,"?"]
      emit site ["bytes.window",dst,cut,"0",n,"?"]
      return dst
  emit site [op,dst,src,a,n,"?"]
  return dst

def Evaluator.openByteView (eval : Evaluator) (e base : Expr) (ty : Core.Ty)
    (dest : Option String) : Compile String := do
  let base ← match base with
    | .window parent site first n => pure (.window (← eval.cutSource parent ty.isExclusiveView) site first n)
    | _ => pure ((← eval.rowReceiver? base).getD base)
  let dst ← dest.elim (freshSlot ty.spelling) pure
  if ← readsByteColumn indexedTable? base then return ← eval.value base (some dst)
  -- The cut counts in its parent's units. The final selector can
  -- supply a different layout after the coordinates are evaluated.
  if let .window parent _ first count := base then
    let range := if ty.isExclusiveView then Expr.unary (e.site.token "edit") base else base
    return ← eval.readWindow range parent e.site first count (some dst) none (some ty)
  let direct ← fieldType? base
  let path ← if direct.isSome then pure none else indexedPath? base
  let storage := (direct <|> path.map (·.ty)).bind (← get).calls.storageType?
  if let some raw := storage.filter Callables.octetSequence then
    if let some path := path then
      if !ty.isExclusiveView && raw.referent matches .array .. then
        return ← eval.readPath base path (some dst)
    return ← eval.value (wholeOctets base e.site raw ty.isExclusiveView) (some dst)
  let count ← freshWord
  eval.withPackedView base ty.isExclusiveView fun owner _ => do
    emit e.site ["bytes.len",count,owner]
    let mut src := owner
    if let some raw := (← get).calls.rawBridge? (← placeType owner) ty (← dest.mapM placeType).join then
      src ← freshSlot raw.spelling
      emit e.site ["bytes.window",src,owner,"0",count,"?"]
    emit e.site ["bytes.window",dst,src,"0",count,"?"]
  return dst

def Evaluator.readByteView (eval : Evaluator) (e base : Expr) (ty : Core.Ty)
    (dest expected : Option String) : Compile String := do
  if let some given := ((← dest.mapM placeType).join <|> expected).bind (← get).calls.storageType? then
    if given.isByteView && !ty.lendsView given then
      problem (e.site.token "") s!"expected {given.spelling}, found {ty.spelling}"
  eval.openByteView e base ty dest

def Evaluator.readField (eval : Evaluator) (e base : Expr) (field : Token)
    (dest expected : Option String) : Compile String := do
  match byteLiteralProperty? base field.text with
  | .error why => problem (base.site.token "") why
  | .ok (some n) =>
    let out ← resultPlace dest
    emit field.toSite ["set",out,toString n]
    return out
  | .ok none => pure ()
  if let some path ← indexedPath? e then return ← eval.readPath e path dest
  if let some part := EncodingPart.ofName? field.text then
    let inferred ← initialHint base
    if let some hint ← encodingType? field inferred then
      let x ← eval.numberInput base false
      -- A call can resolve a more precise type from its live inputs.
      let actual := (← placeType x).getD inferred
      let some src ← if actual == inferred then pure (some hint) else encodingType? field actual
        | problem field "expected a numeric encoding"
      return ← scalarProjection field part src x dest
  if let some row ← eval.rowReceiver? base then return ← eval.value (.field row field) dest
  if descriptorField field.text then
    if let some path ← indexedPath? base then
      let src ← match ← path.arrayWindow? with
        | some w => w.openView base.site eval.coordinateInput false none none
        | none => eval.borrow {field with text := "&"} base none (some path)
      let out ← resultPlace dest
      emit field.toSite (Core.FieldProjection.words out src [field.text])
      emit field.toSite ["drop",src]
      return out
  let stride := field.text == "stride"
  if stride || field.text == "len" then
    let st ← get
    let cut ← st.calls.cutCount? declaredByteType? e st.path (fun x => st.types[x]? == some "word")
    if let some (.inl count) := cut then return ← eval.value count dest
    if let some (input,ty) ← (if stride then byteExtent? else indexedBytes?) base then
      let width := ty.packedFormat?.elim 1 (·.layout.bytes)
      let direct := if stride then some (toString width) else cut.bind Sum.getRight?
      if let some value := direct then
        let out ← resultPlace dest
        eval.withPackedView input false fun _ _ => emit field.toSite ["set",out,value]
        return out
      let shift := width.log2
      let powerOfTwo := width == 2 ^ shift
      let raw ← if powerOfTwo then resultPlace dest else freshWord
      if (placePath input).isSome && (← declaredByteType? input).any Callables.octetSequence then
        discard <| eval.value (.field input field) (some raw)
      else eval.withPackedView input false fun root op => emit field.toSite [Callables.lengthOp op,raw,root]
      if powerOfTwo then
        if width > 1 then emit field.toSite ["shr",raw,raw,toString shift]
        return raw
      let out ← resultPlace dest
      emit field.toSite ["divmod",out,raw,raw,toString width,"?"]
      return out
  let place ← resolvePlace field e
  if place.fields.isEmpty then return ← assignSlot field.toSite dest place.root
  let st ← get
  let property := descriptorField field.text
  let nested := property && place.fields.length > 1
  let source := fun (_ : Unit) =>
    st.types[place.root]?.bind (fun parent => (st.shapes.project parent place.fields).toOption)
  if let some dst := dest then
    if st.calls.wholeField (← placeType dst) source then
      unless st.choiceLenders?.any (·.receives dst) do
        return ← assignSlot field.toSite dest (← place.borrow field none)
      emit field.toSite ["borrow.place",dst,place.path]
      return dst
  let ty := if dest.isSome && !nested then none else source ()
  let r ← match dest with
    | some name => pure name
    | none => freshSlot (ty.getD (if property || stride then "word" else expected.getD "word"))
  if nested && ty.isNone then
    let parent := {place with fields := place.fields.dropLast}
    let view ← freshSlot (← parent.borrowType field)
    emit field.toSite (Core.FieldProjection.words view place.root parent.fields (borrow := true))
    emit field.toSite (Core.FieldProjection.words r view [field.text])
    emit field.toSite ["drop",view]
  else emit field.toSite (Core.FieldProjection.words r place.root place.fields)
  return r

def Evaluator.readPacked (eval : Evaluator) (e : Expr) (p : PackedIndex) (dest : Option String) : Compile String := do
  let s := e.site
  let src ← match e with
    | .field .. => pure ((← eval.rowReceiver? p.source).getD p.source)
    | _ => if p.order?.isSome then eval.prepareSelection p.source else pure p.source
  return ← packedRead s p.format.precision dest fun r =>
    eval.withPackedView src false (cell? := some p) fun root op => do
      let offset := do cellOffset s p.stride (← eval.coordinateInput p.pos)
      if let some (_,order) := p.order? then
        let (endian,i) ← Observe.group do
          let endian ← holdBefore order (← inputSlot (eval.wordInput order)) p.pos
          return (endian,← offset)
        endianAccess s p.format endian fun name => emit s [op,r,root,i,name,"?"]
      else emit s [op,r,root,← offset,p.format.layout.spelling,"?"]

def Evaluator.readIndex (eval : Evaluator) (e base : Expr) (s : Site) (idx : Expr)
    (dest : Option String) : Compile String := do
  let declared ← fieldType? base
  if let some ty := declared then
    if let some (kind,elem) := (← get).shapes.indexed? ty then
      if let some loan ← eval.lendCell? e dest elem (kind == "view") then return loan
      let place ← resolvePlace (s.token "[") base
      let root ← if place.fields.isEmpty then pure place.root else place.borrow (s.token "[") none
      let out ← match dest with | some d => pure d | none => freshSlot elem
      readIndexed s kind elem root (← eval.coordinateInput idx) out (root != place.root)
      return out
  else if let some ⟨t,kind⟩ ← indexedTable? base then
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
  if idx.bytePosition?.isNone then
    let ty ← if declared.isSome then pure declared else pure ((← indexedPath? base).map (·.ty))
    match base,ty.bind (← get).calls.wordView? with
    | .name t, some kind =>
      let out ← resultPlace dest
      let root ← resolveOperand t
      emit s [kind ++ ".load",out,root,← eval.coordinateInput idx,"?"]
      return out
    | _, some "owner" =>
      -- Acquire the field or resident before evaluating its word index.
      let out ← resultPlace dest
      let loan ← eval.value (.unary (s.token "&") base)
      emit s ["ref.load",out,loan,← eval.coordinateInput idx,"?"]
      emit s ["drop",loan]
      return out
    | _,_ => pure ()
  if let some path ← indexedPath? e then return ← eval.readPath e path dest
  if let some row ← eval.rowReceiver? base then return ← eval.value (.index row s idx) dest
  if let some p ← packedIndex? e then return ← eval.readPacked e p dest
  if let .field _ tag := base then problem tag "unknown byte layout"
  let .name t := base | problem (s.token "[") "expected a named view"
  let _ ← resolveOperand t
  problem t "expected a byte or word view"

end Vive.Surface.Frame.Expressions
