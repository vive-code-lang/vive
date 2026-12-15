-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.ByteTable
import Vive.Compiler.Correspondence.Framed.PathOperations

/-! Select a field or index from its receiver type. Host views retain
    the declared path at every step. Indexed storage obtains a loan
    for the selected cell, releases it after the copy and publishes a
    replacement through the receiver's checked exchange. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Expr)

private def hostStep (path : Surface.Host.Path) (base : Input) (coordinate : Option Input)
    (target : Option String) : Read String := do
  let some step := path.steps.back? | throw "expected a host selection"
  let storage := (← read).calls.hostStorage path.type
  let from_ ← base.eval none
  let directly := (← target.mapM typeOf).join.bind (← read).calls.hostType? == some path.type
  let dst ← result (if directly then target else none) storage
  match step with
  | .field site owner field _ => effect site "field" [dst, from_, owner ++ "." ++ field]
  | .index site _ _ =>
    let some pos := coordinate | throw "missing host index"
    effect site "get" [dst, from_, ← pos.coordinateInput] .propagate
  | .length site => effect site "len" [dst, from_]
  if directly then return dst
  put base.term.site target dst

private def cellQuery (step : Subscript) (site : Site) (base : Expr) (pos : Input) (first row out : String)
    (snapshot borrowed : Bool) : Read {q : Indexed.Cells.Query // q.expr = .index base site pos.term ∧ q.snapshot = snapshot} := do
  let before ← checkpoint pos.term.site
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let index ← pos.coordinateInput
  let ready ← checkpoint pos.term.site
  let (published,opened?) ← publishCell site step row index out borrowed
  if snapshot then effect site "clear" [row]
  let ready := opened?.getD ready
  let coord := Windows.Coordinate.mk pos.term scope index index before ready ready
  let query := Indexed.Cells.Query.mk base site coord step.content first row out snapshot published
  return ⟨query,rfl,rfl⟩

private def readCell (step : Subscript) (site : Site) (base : Expr) (pos : Input) (first row out : String)
    (snapshot borrowed : Bool) : Read String := do
  let q ← cellQuery step site base pos first row out snapshot borrowed
  modify fun s => {s with program := {s.program with lookups := s.program.lookups.push q.val}}
  return q.val.output

private theorem readCell_recorded (pos : Input)
    (read_ : ((readCell step site base pos first row out snapshot borrowed).run ctx).run s = .ok (dst,done)) :
    ∃ q ∈ done.program.lookups.toList, q.expr = .index base site pos.term ∧ q.snapshot = snapshot ∧ q.output = dst := by
  obtain ⟨⟨q,st⟩,_,eq⟩ := Core.Result.bind_ok read_
  cases eq
  exact ⟨q.val,by simp,q.property.1,q.property.2,rfl⟩

private def singleCell (step : Subscript) (site : Site) (base : Term) (pos : Input)
    (target : Option String) (ty : String) : Read String := do
  let first ← checkpoint base.term.site
  let (root,fields) ← address base.term
  let place ← if fields.isEmpty then pure root else borrow site base.term none
  let out ← result target ty
  readCell step site base.term pos first place out false (!fields.isEmpty)

private def snapshotCell (step : Subscript) (site : Site) (base : Term) (pos : Input) (out : String) : Read String := do
  let first ← checkpoint base.term.site
  let row ← base.toInput.word
  readCell step site base.term pos first row out true false

def snapshotNeeded (edits : Expr → Bool) (coordinates : Array Input) :=
  coordinates.toList.tail.any (edits ·.term)

def singleIndex (p : Selected) (step : Subscript) := p.steps.size == 1 && step.fields.isEmpty

private def fieldQuery (site : Site) (p : Selected) (input : Input) (out : String) (fields : List String) :
    Read {q : Indexed.Fields.Query // q.path = p.path ∧ q.output = out} := do
  let row ← input.word
  let ready ← checkpoint site
  effect site "read.place" ([out,row] ++ fields)
  effect site "clear" [row]
  return ⟨⟨p.path,row,out,ready⟩,rfl,rfl⟩

private def fieldRead (site : Site) (p : Selected) (base : Term) (out : String) (fields : List String) : Read Unit := do
  let q ← fieldQuery site p (base.element?.getD base.toInput) out fields
  modify fun s => {s with program := {s.program with fieldReads := s.program.fieldReads.push q.val}}

def CapturedField (e : Expr) (dst : String) (s : Environment) :=
  ∃ q ∈ s.program.fieldReads.toList, q.path.rebuild = e ∧ q.output = dst

private theorem fieldRead_recorded (ok : ((fieldRead site p base dst fields).run ctx).run s = .ok ((),out)) :
    CapturedField p.path.rebuild dst out := by
  obtain ⟨⟨q,_⟩,_,eq⟩ := Core.Result.bind_ok ok
  cases eq
  exact ⟨q.val,by simp,congrArg PlacePath.rebuild q.property.1,q.property.2⟩

private def selectedRead (edits : Expr → Bool) (site : Site) (p : Selected) (base : Term)
    (index : Option Input) (coordinates : Array Input) (target : Option String) : Read String := do
  let some step := p.steps.back? | throw "missing subscript"
  if singleIndex p step then
    let some pos := index | throw "missing coordinate"
    return ← singleCell step site base pos target p.ty
  let out ← result target p.ty
  if snapshotNeeded edits coordinates then
    if let some pos := index then return ← snapshotCell step site base pos out
    fieldRead site p base out step.fields
  else readPath site p coordinates out
  return out

def wordLiteral (site : Site) (n : Nat) : Input :=
  {term := .literalAt site n, eval := fun dst => put site dst (toString n)}

/-- Use the word shift and mask rules. Save the payload before evaluating
    an index that can edit it, including when the mask is zero. -/
private def selectBits (affects : Expr → Expr → Bool) (source : Input) (start : Option Input) (count : Input) : Input :=
  let field := source.term.site
  let selected := start.elim source (operation (field.token ">>") source)
  if count.term matches .literal _ 64 then selected else
  let mask := match count.term with
    | .literal _ n => wordLiteral field (2 ^ n - 1)
    | _ =>
      let offset := operation (field.token "-%") (wordLiteral field 64) count
      operation (field.token ">>%") (wordLiteral field (UInt64.size - 1)) offset
  operation (field.token "&") selected mask
where
  operation (op : Surface.Token) (a b : Input) : Input :=
    {term := .binary op a.term b.term, eval := fun dst => do
      let x ← holdBeforeWith affects a.term (← inputSlot a.word) b.term
      let y ← b.numberInput
      consumes [x]
      calculate op x.saved y dst}

def bitSlice? (affects : Expr → Expr → Bool) (source start count : Input) : Read (Option Input) := do
  let .field base {text := "bits", ..} := source.term | return none
  if (← encodingPart? source.term).isNone || (← indexedTable? source.term).isSome then return none
  let owner ← source.resultPath?.elim (typeFor base) ResultPath.parentType
  unless (← encodingType? owner).isSome do return none
  let width ← liftM (Surface.Frame.bitCount count.term)
  let index := if start.term matches .literal _ 0 then none else some start
  return some (selectBits affects source index {count with term := width})

private def rawEncoding (site : Site) (value : String) (kind : Core.Ty) (dst : Option String) : Read String := do
  if kind == .word && !value.isNat then return ← put site dst value
  receiveNumber site "word" dst none fun out => do
    let integer := kind matches .integer .. | .octet ||
      (kind matches .var _ && (← read).source.environment.shapes.isInteger kind.spelling)
    effect site (if kind == .word then "set" else if integer then "int.bits" else "fp.bits") [out,value]

/-- The window still evaluates its two coordinates in its original units. -/
def projectWindow (site : Site) (window : Input) (ty : Core.Ty) (dst : Option String) : Read String := do
  let some w := window.window? | throw "missing projected range"
  let edit := ty.isExclusiveView
  let w ← w.cutSource edit
  let out ← result dst ty.spelling
  let root := ((← byteProjection? w.parent).map Prod.fst).getD w.parent
  let some raw := (← read).calls.rawBridge? (some (← typeFor root)) ty
    | return ← w.open window.term.site edit (some out)
  let src ← w.open window.term.site edit (some (← temporary raw.spelling))
  wholeBytes site (.name (site.token src)) ty (some out)

private def packedWindow (window : Input) : Read (String × String) := do
  let some ty := (← read).calls.storageType? (← window.typeHint) | throw "unknown packed window"
  let root := Surface.Frame.Expressions.wireSource window.term
  let raw := (Surface.Frame.fieldPath root).1 matches .index ..
  let (carrier,op) := Surface.Frame.Callables.packedCarrier (if raw then .bytes else ty) false
  return (← window.eval (some (← temporary carrier)),op)

private def extent (key : Surface.Token) (window : Input) (ty : Core.Ty)
    (endpoint dst : Option String) : Read String := do
  let site := key.toSite
  let direct := if key.text == "stride" then some (toString (ty.packedFormat?.elim 1 (·.layout.bytes))) else endpoint
  let run := fun out => do
    let (src,op) ← packedWindow window
    if let some value := direct then effect site "set" [out,value]
    else effect site (Surface.Frame.Callables.lengthOp op) [out,src]
    effect window.term.site "drop" [src]
  if direct.isSome then
    let out ← result dst
    run out
    return out
  packedCount site ty dst run

/-- The loan carries the extent of the same row that supplied its address. -/
def Selected.loan (p : Selected) (site : Site) (positions : Array Input) (dst : Option String) : Read String := do
  if p.view then
    let some (.array _ elem) := (← read).calls.storageType? p.ty | throw "missing projected array"
    return ← p.lend site (positions.map Input.coordinateInput) elem false dst (← dst.bindM typeOf)
  put site dst (← borrowPath site site p positions none)

private def selectedBytes (origin : Expr) (p : Selected) (positions : Array Input) : Input where
  term := origin
  hint? := some (fun _ => pure "bytes")
  eval := p.loan origin.site positions

/-- Select storage before running the optional order and the index. A fixed
    array is a value, so an operand that can replace it needs an earlier copy. -/
def readPackedField (affects : Bool → Expr → Expr → Bool) (site : Site) (src : Expr) (selector : Term)
    (fmt : Surface.Frame.PackedLayout) (width : Nat) (pos : Input) (order : Option Input)
    (dst : Option String) : Read String :=
  packedRead site fmt.precision dst fun bits => do
    let access := fun root op => do
      let held ← order.mapM fun ord => do holdBeforeWith (affects false) ord.term (← inputSlot ord.wordInput) pos.term
      let offset ← byteOffset site (← pos.coordinateInput) width
      let load_ := fun layout => effect site op [bits,root,offset,layout] .propagate
      if let some endian := held then
        consumes [endian]
        packedOrder site fmt endian.saved load_
      else load_ fmt.raw
    let window := fun (w : Input) => do
      let (base,op) ← packedWindow w
      access base op
      effect w.term.site "drop" [base]
    let receiver := selector.element?.getD selector.toInput
    if src matches .window .. then return ← window receiver
    if ← Surface.Frame.readsByteColumn indexedTable? src then return ← window receiver
    if let some ty@(.array _ .octet) ← declaredType? src then
      let path ← selected? src
      if affects false src pos.term || order.any (affects false src ·.term) then
        let item ← temporary ty.spelling
        if src matches .field .. then
          if let some p := path then
            discard <| selectedRead (affects true src) src.site p selector none selector.coordinates (some item)
          else discard <| projection src (some item)
        else discard <| receiver.eval (some item)
        withPackedSource (.name (src.site.token item)) false access
        return ← effect site "clear" [item]
      if let some p := path then return ← window (selectedBytes src p selector.coordinates)
    withPackedSource src false access

def rowReceiver? (root : Input) : Expr → Read (Option Expr) :=
  Surface.Frame.ByteTable.selectRow? fun source => do
    let some step := (← selected? source).bind (·.steps.back?) | return none
    unless step.content == .descriptor do return none
    return some (← root.eval none)

private def readField (affects : Bool → Expr → Expr → Bool) (e : Expr) (base : Term) (index : Option Input) (coordinates : Array Input)
    (dst : Option String) : Read String := do
  let root := base.element?.getD base.toInput
  if let some row ← rowReceiver? root base.term then
    if let some pos := index then return ← load e.site row pos.coordinateInput dst pos.term.bytePosition?.isSome
    if let .field _ key := e then return ← projection (.field row key) dst
  let held := (root.term matches .window ..) || (← Surface.Frame.readsByteColumn indexedTable? root.term)
  if let .field _ key := e then
    if let .typeQuery ty := key.role then
      let out ← result dst
      effect key.toSite key.text [out,ty]
      return out
    if let .endpoint ty := key.role then
      return ← receiveNumber key.toSite ty dst none fun out => do
        if key.text == "inf" || key.text == "nan" then
          let some ps := (← read).source.environment.shapes.floatPrecisions? ty | throw "expected a floating type"
          let bits := ps.map fun p => toString (Surface.Frame.specialBits p (key.text == "nan"))
          effect key.toSite "fp.from_bits" (out :: bits)
        else effect key.toSite "int.set" [out,ty ++ "." ++ key.text]
    if let some (src,fmt,offset) ← (← read).calls.fixedMember? declaredType? e then
      return ← readPackedField affects e.site src base (.ofFormat fmt) 1 (wordLiteral e.site offset) none dst
    let st ← get
    let cut ← (← read).calls.cutCount? declaredType? e st.scope.names.place (fun x => st.types[x]? == some "word")
    if let some (.inl count) := cut then return ← projection count dst
    let endpoint := cut.bind Sum.getRight?
    let property := key.text == "len" || key.text == "stride"
    if let some (src,ty) ← byteProjection? (if property then base.term else e) then
      if let some (.array _ .octet) ← declaredType? src then
        if let some p ← selected? src then
          let loan := selectedBytes src p coordinates
          if property then return ← extent key loan ty endpoint dst
          return ← loan.eval (some (← result dst ty.spelling))
    if held then
      if let some (src,ty) ← byteProjection? e then
        if src matches .window .. then return ← projectWindow e.site root ty dst
        if ← Surface.Frame.readsByteColumn indexedTable? src then
          return ← root.eval (some (← result dst ty.spelling))
      if property then
        if let some ty := (← read).calls.storageType? (← typeFor base.term) then
          if Surface.Frame.Callables.byteStorage ty then return ← extent key root ty endpoint dst
    if let some part ← encodingPart? e then
      let inferred ← typeFor base.term
      if (← encodingType? inferred).isSome then
        let value ← base.toInput.numberInput false
        let some ty ← encodingType? ((← typeOf value).getD inferred) | throw "expected a numeric encoding"
        let some (offset, width) := Surface.Frame.encodingWindow? part ty | do
          let .var name := ty | throw "unknown stored width"
          let raw ← rawEncoding e.site value ty none
          let k ← temporary
          effect e.site "type.bit_width" [k,name]
          if part matches .msb then effect e.site "sub" [k,k,"1"]
          else effect e.site "shr" [k,k,"1"]
          if part matches .msb | .high then effect e.site "shr" [raw,raw,k]
          let mask ← if part matches .msb then pure "1" else do
            effect e.site "shl" [k,"1",k]
            effect e.site "sub" [k,k,"1"]
            pure k
          let out ← result dst
          effect e.site "and" [out,raw,mask]
          return out
        let bits : Input := {term := e, eval := rawEncoding e.site value ty}
        let start := if offset == 0 then none else some (wordLiteral e.site offset)
        let count := if offset + width == 64 then 64 else width
        return ← (selectBits (affects false) bits start (wordLiteral e.site count)).eval dst
    if Surface.Frame.descriptorField key.text then
      if let some parent ← selected? base.term then
        let view ← if parent.view then parent.loan base.term.site coordinates none
          else borrowPath e.site base.term.site parent coordinates none
        let out ← result dst
        effect e.site "read.place" [out,view,key.text]
        effect e.site "drop" [view]
        return out
  let some pos := index | projection e dst
  if let some bits ← bitSlice? (affects false) base.toInput pos (wordLiteral e.site 1) then return ← bits.eval dst
  let p ← selected? base.term
  let calls := (← read).calls
  if (← ownerField base.term) || p.any (fun row => calls.storageType? row.ty matches some .owner) then
    let out ← result dst
    let loan ← match p with
      | none => borrow e.site base.term none
      | some row => borrowPath e.site base.term.site row base.coordinates none
    effect e.site "ref.load" [out,loan,← pos.coordinateInput] .propagate
    effect e.site "drop" [loan]
    return out
  let (typed,width) ← byteAccess base.term pos.term.bytePosition?.isSome
  if let .field src key := typed then
    if let some fmt := Surface.Frame.PackedLayout.parse? key.text then
      return ← readPackedField affects e.site src base fmt width pos none dst
  load e.site base.term pos.coordinateInput dst pos.term.bytePosition?.isSome

private def readPlace (affects : Bool → Expr → Expr → Bool) (e : Expr) (base : Term) (index : Option Input) (coordinates : Array Input)
    (dst : Option String) (contextual := false) : Read String := do
  if let some path ← hostPath? e then return ← hostStep path base.toInput index dst
  if let some p ← selected? e then
    let value := selectedRead (affects true e) e.site p base index coordinates
    if contextual && dst.isSome then
      match (← read).calls.indexedLoan? (← dst.bindM typeOf) p.ty p.view with
      | some .view | some .resident => return ← p.loan e.site coordinates dst
      | some .descriptor => return ← put e.site dst (← value none)
      | none => pure ()
    return ← value dst
  readField affects e base index coordinates dst

def sequencePlace (e : Expr) (positions : Array Input) (window := false) : Read (Option SequencePlace) := do
  if let some path := components e then return ← namedSequence path
  let sequence := (← read).calls.viewStorage
  let some p ← selected? e | return none
  if !sequence p.ty || p.view || (!window && snapshotNeeded mayWrite positions) then return none
  return some (← loanPath e.site p positions)

/-- Resolve subscript effects in the lexical scope at the start of the read. -/
abbrev IndexEffects := Context → Environment → Bool → Expr → Expr → Bool

def selectionWith (affects : IndexEffects) (e : Expr) (base : Term) (index : Option Input) : Term :=
  let coordinates := index.elim base.coordinates base.coordinates.push
  let whole := if index.isSome then none else some (base.element?.getD base.toInput)
  let select (contextual : Bool) (dst : Option String) : Read String := fun ctx s =>
    ((readPlace (affects ctx s) e base index coordinates dst contextual).run ctx).run s
  {scalar e (select false) with
    coordinates, element? := whole, sequence? := some (sequencePlace e coordinates),
    produce? := if coordinates.isEmpty then none else some (fun _ => select true)}

def CapturedLookup (e : Expr) (snapshot : Bool) (dst : String) (s : Environment) :=
  ∃ q ∈ s.program.lookups.toList, q.expr = e ∧ q.snapshot = snapshot ∧ q.output = dst

private theorem selected_recorded (base : Term) (pos : Input) {p : Selected} (last : p.steps.back? = some step)
    (category : singleIndex p step || snapshotNeeded edits coordinates)
    (ran : ((selectedRead edits site p base (some pos) coordinates target).run ctx).run state = .ok (dst,out)) :
    CapturedLookup (.index base.term site pos.term) (!singleIndex p step) dst out := by
  unfold selectedRead at ran
  rw [last] at ran
  unfold singleIndex at *
  cases h : p.steps.size == 1 && step.fields.isEmpty
  · simp only [h,Bool.false_or] at category
    simp only [h,Bool.false_eq_true,category,↓reduceIte,bind_pure] at ran
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok ran
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    exact readCell_recorded pos tail_
  · simp only [h,↓reduceIte,bind_pure] at ran
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok ran
    obtain ⟨⟨⟨_,_⟩,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    dsimp only at tail_
    split at tail_
    all_goals
      obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
      try exact readCell_recorded pos tail_
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    exact readCell_recorded pos tail_

private theorem read_step {f : Read α} {k : α → Read β}
    (h : (f.run ctx).run s = .ok (v,t)) :
    ((f >>= k).run ctx).run s = ((k v).run ctx).run t := by
  simp only [ReaderT.run_bind,StateT.run_bind,h]
  rfl

private theorem selection_run {affects : IndexEffects} (base : Term) (pos : Option Input)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (ran : (((selectionWith affects e base pos).eval target).run ctx).run state = .ok (dst,out)) :
    ((selectedRead (affects ctx state true e) e.site p base pos
      (pos.elim base.coordinates base.coordinates.push) target).run ctx).run ready = .ok (dst,out) := by
  simp only [selectionWith,scalar,scalarInput,ReaderT.run,StateT.run] at ran
  change ((readPlace (affects ctx state) e base pos
    (pos.elim base.coordinates base.coordinates.push) target).run ctx).run state = .ok (dst,out) at ran
  simpa only [readPlace,Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind,bind_pure,read_step host,read_step typed] using ran

theorem selection_recorded {affects : IndexEffects} (base : Term) (pos : Input)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (last : p.steps.back? = some step)
    (category : singleIndex p step || snapshotNeeded (affects ctx state true e) (base.coordinates.push pos))
    (ran : (((selectionWith affects e base (some pos)).eval target).run ctx).run state = .ok (dst,out)) :
    CapturedLookup (.index base.term e.site pos.term) (!singleIndex p step) dst out := by
  have selected := selection_run base (some pos) host typed ran
  exact selected_recorded base pos last category selected

theorem selection_path {affects : IndexEffects} (base : Term) (pos : Option Input)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (last : p.steps.back? = some step)
    (nested : singleIndex p step = false)
    (quiet : snapshotNeeded (affects ctx state true e) (selectionWith affects e base pos).coordinates = false)
    (ran : (((selectionWith affects e base pos).eval target).run ctx).run state = .ok (dst,out)) :
    CapturedPath p.view e dst out := by
  have tail_ := selection_run base pos host typed ran
  simp only [selectionWith] at quiet
  simp only [bind_pure,selectedRead,last,nested,Bool.false_eq_true,↓reduceIte] at tail_
  obtain ⟨⟨_,_⟩,_,u⟩ := Core.Result.bind_ok tail_
  simp only [quiet,Bool.false_eq_true,↓reduceIte,bind_pure] at u
  obtain ⟨⟨_,_⟩,read_,eq⟩ := Core.Result.bind_ok u
  cases eq
  have found := readPath_recorded read_
  rw [PlacePath.exact (selected_source typed)] at found
  exact found

theorem selection_field {affects : IndexEffects} (base : Term)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (last : p.steps.back? = some step)
    (nested : singleIndex p step = false)
    (quiet : snapshotNeeded (affects ctx state true e) (selectionWith affects e base none).coordinates = true)
    (ran : (((selectionWith affects e base none).eval target).run ctx).run state = .ok (dst,out)) :
    CapturedField e dst out := by
  have tail_ := selection_run base none host typed ran
  simp only [selectionWith] at quiet
  simp only [bind_pure,selectedRead,last,nested,Bool.false_eq_true,↓reduceIte] at tail_
  obtain ⟨⟨_,_⟩,_,u⟩ := Core.Result.bind_ok tail_
  simp only [quiet,Bool.false_eq_true,↓reduceIte,bind_pure] at u
  obtain ⟨⟨_,_⟩,read_,eq⟩ := Core.Result.bind_ok u
  cases eq
  have found := fieldRead_recorded read_
  rw [PlacePath.exact (selected_source typed)] at found
  exact found

theorem selection_view {affects : IndexEffects} (base : Term) (pos : Option Input)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (last : p.steps.back? = some step)
    (nested : singleIndex p step = false)
    (quiet : snapshotNeeded (affects ctx state true e) (selectionWith affects e base pos).coordinates = false)
    (view : p.steps[0]?.any (·.kind == "view"))
    (ran : (((selectionWith affects e base pos).eval target).run ctx).run state = .ok (dst,out)) :
    CapturedView e dst out := by
  simpa [Selected.view,view] using selection_path base pos host typed last nested quiet ran

structure Indexed.Inputs extends ResidentSource where
  rhs : Input
  source : rhs.term = value
  terms : List Input
  positions : terms.map Input.term = path.coordinates

private abbrev Pairing := Surface.Frame.ScalarRead × Windows.Coordinate

private def positions (affects : IndexEffects) (rhs? : Option Expr) (remaining : Nat) : (xs : List Input) →
    Read {ps : List Pairing // (ps.map Prod.snd).map Windows.Coordinate.expr = xs.map Input.term}
  | [] => pure ⟨[],rfl⟩
  | x :: xs => do
    let ctx ← read
    let count := if ctx.editsInput x.term then remaining - 1 else remaining
    let state ← get
    let scope := PlaceScope.mk state.scope.names state.types ctx.source.environment.shapes
    let first ← checkpoint x.term.site
    let later := if count > 0 then none else rhs?
    let index ← inputSlot x.coordinateInput (later.elim true mayWrite)
    let ready ← checkpoint x.term.site
    let r ← later.elim (hold x.term index) (holdBeforeWith (affects ctx (← get) false) x.term index)
    let c := Windows.Coordinate.mk x.term scope index.1 r.saved first ready ready
    let rest ← positions affects rhs? count xs
    return ⟨(r,c)::rest.val,by simp only [List.map_cons,c,rest.property]⟩

/-- Replace a nested value by rebuilding its enclosing elements from
    the inside out. Each exchange occurs after its child succeeded. -/
private def exchange (site : Site) (value root : String) : List (Subscript × String) → Read Unit
  | [] => do
    let old ← temporary ((← typeOf value).get!)
    effect site "move" [root,old]
    effect site "move" [value,root]
    effect site "move" [old,value]
  | (step, i) :: rest => do
    let item ← if rest.isEmpty && step.fields.isEmpty then pure value else do
      let tmp ← temporary step.element
      cell site step root i tmp
      exchange site value (".".intercalate (tmp :: step.fields)) rest
      pure tmp
    effect site (step.kind ++ ".exchange") [root,i,item] .propagate
    if item != value then effect site "clear" [item]

/-- The same route either exchanges a typed value or edits the bytes of
    its selected array. The latter's command plan is tied to the original
    assignment, including the selector used to recover its format. -/
private inductive WriteSource where
  | exchange (assignment : EditorSource)
  | octets (assignment : WrittenStore) (fmt : String)

private def WriteSource.child : WriteSource → Read WriteSource
  | .exchange s =>
    let i := s.outer.val + 1
    if h : i < s.path.coordinates.length then pure (.exchange {s with outer := ⟨i,h⟩})
    else throw "missing resident coordinate"
  | s => pure s

private def WriteSource.frame (row ty : String) (n : Nat) : WriteSource →
    List String × List (String × String) × FrameOrigin
  | .exchange s => (s.arguments,s.slots row ty,.resident s row ty)
  | .octets s _ =>
    let coords := (List.range n).map fun i => "index" ++ toString i
    let args := coords ++ ["start","count","offset"]
    let slots := [("row",row)] ++ (args ++ ["value"]).map (·,"word")
    let sig : Source.Signature :=
      {entry := slots.map (Source.Field.slot ∘ EditorSource.formal),ok := ⟨true,[]⟩,err := ⟨true,[]⟩}
    (args,slots,.octets s sig)

private def editor (site : Site) (writing : WriteSource) (first : Subscript)
    (tail : List Subscript) (ty : String) (next : Option Surface.Frame.WorkerName) : Read Program := do
  let (indices,slots,origin) := writing.frame first.element ty tail.length
  let place := ".".intercalate ("row" :: first.fields)
  let body : Read Unit := do
    match next with
    | some w => effect site "edit.call" ([w.target, place] ++ indices ++ ["value"]) .propagate
    | none =>
      match writing with
      | .exchange _ => exchange site "value" place (tail.zip indices)
      | .octets _ fmt =>
        let window ← temporary "mutbytes"
        effect site "view.open" [window,place,"start","count"] .propagate
        effect site "bytes.write" [window,"offset",fmt,"value"] .propagate
        effect site "drop" [window]
    append site (.finish true)
    if (← get).propagated then
      mark site "(ordinary refusal)"
      append site (.finish false)
  let from_ := (← get).program.scopePath
  let start : Environment := {types := Std.HashMap.ofList slots}
  let (_,out) ← liftM ((body.run (← read)).run start)
  return {out.program with scopePath := from_, origin}

private def residentWorker (site : Site) (writing : WriteSource) (ty : String)
    (first : Subscript) (tail : List Subscript) : Read Surface.Frame.WorkerName := do
  let next ← match tail with
    | [] => pure none
    | step :: rest =>
      if Surface.Frame.residentExchange step.kind ((writing matches .octets ..) || !step.fields.isEmpty || !rest.isEmpty) then
        some <$> residentWorker site (← writing.child) ty step rest
      else pure none
  let fmt := match writing with | .octets _ f => some f | .exchange _ => none
  let key := Surface.Frame.editorKey first.element ((first :: tail).map (·.fields)) fmt
  let (w,created) ← intern .exchange key
  if created then
    let body ← editor site writing first tail ty next
    modify fun s => {s with workers := s.workers.push (w.declaration,body)}
  return w

private def callEditor (site : Site) (w : Surface.Frame.WorkerName) (p : Selected)
    (coords : List String) (value : String) : Read Unit := do
  let args ← coords.mapM fun x => do
    let dst ← temporary
    effect site "set" [dst,x]
    return dst
  effect site "edit.call" ([w.target,p.root] ++ args ++ [value]) .propagate

private def edit (site : Site) (first : Subscript) (tail : List Subscript) (p : Selected)
    (coords : List Surface.Frame.ScalarRead) (value : String) (origin : ResidentSource) : Read Unit := do
  let w ← residentWorker site (.exchange ⟨origin,⟨0,origin.indexed⟩⟩) p.ty first tail
  callEditor site w p (coords.map (·.saved)) value

def publishOctets (site : Site) (origin : WrittenStore) (p : Selected) (coords : List String)
    (start count offset fmt value : String) : Read Unit := do
  let first :: rest := p.steps.toList | throw "missing indexed row"
  let saved ← temporary
  effect site "set" [saved,value]
  let w ← residentWorker site (.octets origin fmt) "word" first rest
  callEditor site w p (coords ++ [start,count,offset]) saved
  effect site "clear" [saved]

/-- Confirm lexical lookup of a saved operand before using it as syntax. -/
def savedIndex (e : Expr) (slot : String) : Read Expr := do
  if let .literal _ n := e then
    unless slot == toString n do throw "changed literal update index"
    return e
  let names := (← get).scope.names
  let key := if names.place slot == slot then slot else "#" ++ slot
  unless names.place key == slot do throw "shadowed physical operand"
  return .name (e.site.forwarded key)

def savedPosition (site : Site) (x : String) : Read Expr := do
  if let some k := x.toNat? then return .literalAt site k
  savedIndex (.name (site.token x)) x

private def replacement (affects : IndexEffects) (eval : Expr → Option String → Read String)
    (site : Site) (p : Selected) (target : Indexed.Inputs) (block? : Option (String → Read Unit)) : Read {r : Indexed.Store // r.toResidentSource = target.toResidentSource} := do
  request p.root .edit
  let rhs := target.rhs
  let names := (← get).scope.names
  let ctx ← read
  let saved ← positions affects (if block?.isSome then none else some rhs.term)
    (target.terms.countP (ctx.editsInput ·.term)) target.terms
  let coords := saved.val.map Prod.fst
  let start ← checkpoint rhs.term.site
  let st ← get
  let direct := p.view && target.update.isNone && block?.isNone && match rhs.term with
    | .name n => st.types[st.scope.names.place n.text]?.any (ctx.calls.inlineResult p.ty)
    | _ => false
  let item ← if direct then rhs.readAs none else do
    let item ← temporary p.ty
    if let some op := target.update then
      let indices ← saved.val.reverse.mapM fun (_,c) => savedIndex c.expr c.saved
      let some old := target.path.atIndices indices | throw "missing update coordinates"
      discard <| eval (.binary op old.val.rebuild rhs.term) (some item)
    else if let some supply := block? then supply item
    else discard <| rhs.readAs (some item)
    pure item
  let ready ← checkpoint rhs.term.site
  consumes coords
  let first :: tail := p.steps.toList | throw "missing indexed path"
  if Surface.Frame.residentExchange first.kind (!tail.isEmpty || !first.fields.isEmpty) then
    edit site first tail p coords item target.toResidentSource
  else if first.kind == "view" then
    writeView site p item (saved.val.map Prod.snd)
  else exchange site item p.root (p.steps.toList.zip (coords.map (·.saved)))
  let committed ← checkpoint site
  let refused := (← get).refusal?.getD ""
  unless direct do effect site "clear" [item]
  let store := Indexed.Store.mk target.toResidentSource names (saved.val.map Prod.snd)
    (saved.property.trans target.positions) first.kind item start ready committed refused
  return ⟨store,rfl⟩

def replaceCell (affects : IndexEffects) (eval : Expr → Option String → Read String)
    (site : Site) (place : Selected) (target : Indexed.Inputs) (block? : Option (String → Read Unit)) : Read Unit := do
  let r ← replacement affects eval site place target block?
  modify fun s => {s with program := {s.program with stores := s.program.stores.push r.val}}

theorem replaceCell_recorded (h : ((replaceCell affects eval site p lhs block?).run ctx).run s = .ok ((),done)) :
    ∃ store ∈ done.program.stores.toList, store.toResidentSource = lhs.toResidentSource := by
  obtain ⟨⟨r,state⟩,_,eq⟩ := Core.Result.bind_ok h
  cases eq
  exact ⟨r.val,by simp,r.property⟩

end Vive.Compiler.Correspondence.Framed
