-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Lower

/-! Evaluate write coordinates before the value and commit nested edits from the inside out. -/

namespace Vive.Surface.Frame

open Expressions

private def floatPayload (x : Expr) (precision : IEEE.Precision) : Compile String := do
  let value ← evaluator.value x (some (← freshSlot precision.spelling))
  let bits ← freshWord
  emit x.site ["fp.bits",bits,value]
  return bits

private abbrev FieldWriter := Site → String → Option String → String → Compile Unit

private def writeField (root op : String) : FieldWriter := fun site idx code v =>
  emit site ([op,root,idx] ++ code.toList ++ [v,"?"])

private inductive SequenceAction where
  | read (root op : String)
  | write (put : FieldWriter)

/-- Read or write consecutive byte fields. The starting offset is evaluated
    once. Each individual access can refuse after the preceding fields became
    visible. An edited cursor advances after each successful field, whose
    complete extent is already known to fit the view. -/
private def sequenceFields (action : SequenceAction) : Compile Unit := do
  expect "["
  let e ← syntaxP valueExpression
  expect "]"
  let cursor ← match e with
    | .unary op arg => do
      if op.text != "edit" then pure none else
        let .name n := arg | problem op "an advancing offset must be a word place"
        let place ← writablePlace n "advancing an input offset"
        unless (← placeType place) == some "word" do problem n "expected a word offset"
        pure (some place)
    | _ => pure none
  let start ← match cursor, e with
    | some place, _ => pure place
    | _, .literal .. => expressionValue e
    | _, _ => do
      let slot ← freshWord
      expressionTo slot e
      pure slot
  let mut offset := 0
  repeat
    let layout ← name
    let some format := PackedLayout.parse? layout.text | problem layout "unknown packed layout"
    expect "("
    repeat
      let index ← if offset == 0 then pure start else
        if let some n := start.toNat? then pure (toString (min (n+offset) wordMax))
        else do
          let i ← freshWord
          emit layout.toSite ["add",i,start,toString offset]
          pure i
      let used ← match action with
        | .read root op => do
          let field ← name
          let n ← bindLocal field format.valueType
          if cursor == some n then problem field "the cursor and field destination must be distinct"
          discard <| packedRead field.toSite format.precision (some n) fun bits =>
            emit field.toSite [op,bits,root,index,format.raw,"?"]
          pure index
        | .write put => do
          let rhs ← syntaxP valueExpression
          let (atField, v) ← Observe.group do
            let atField ← if cursor.isSome then holdBefore (.name (e.site.token start)) index rhs else pure index
            return (atField, ← format.precision.elim (evaluator.wordInput rhs) (floatPayload rhs))
          put layout.toSite atField (some format.raw) v
          pure atField
      if cursor.isSome then emit layout.toSite ["add",start,used,toString format.bytes]
      else offset := offset + format.bytes
      if ← accept ")" then break
      expect ","
    if ← accept ";" then break

/-- Exchange through nested indexed values, committing inside out. The
    replacement slot receives the old value. -/
private def exchangePath (site : Site) (root target : String) (steps : Array IndexedStep)
    (indices : Array String) (value : String) : Compile Unit := do
  let mut place := root
  let mut writes := []
  for step in steps, idx in indices, i in [:steps.size] do
    let whole := i + 1 == steps.size && step.fields.isEmpty
    let tmp ← if whole then pure value else freshSlot step.elem
    unless whole do readIndexed site step.kind step.elem place idx tmp
    let op := step.kind ++ ".exchange"
    writes := (op,place,idx,tmp) :: writes
    place := String.intercalate "." (tmp :: step.fields)
  if place != value then
    let old ← freshSlot target
    emit site ["move",place,old]
    emit site ["move",value,place]
    emit site ["move",old,value]
  for (op,dst,idx,tmp) in writes do
    emit site [op,dst,idx,tmp,"?"]
    unless tmp == value do emit site ["clear",tmp]

/-- Each owning collection lends its resident to the next editor. The
    same leaf is shared by paths with a common suffix. -/
private def residentEditor (t : Token) (ty : String) (first : IndexedStep)
    (tail : List IndexedStep) (packed? : Option String := none) : Compile WorkerName := do
  let child ← match tail with
    | next :: rest =>
      if residentExchange next.kind (packed?.isSome || !next.fields.isEmpty || !rest.isEmpty) then
        some <$> residentEditor t ty next rest packed?
      else pure none
    | [] => pure none
  let suffix := editorKey first.elem ((first :: tail).map (·.fields)) packed?
  internWorker .exchange suffix (moduleKey? := some suffix) fun name parent => do
    let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
    let slot := fun name ty => Source.Field.slot {name, type := some ty, live := true}
    let names := (List.range tail.length).map fun i => "index" ++ toString i
    let names := if packed?.isSome then names ++ ["start","count","offset"] else names
    let fields := [slot "row" first.elem] ++ names.map (fun n => slot n "word") ++ [slot "value" ty]
    let sig : Source.Signature := {entry := fields, ok := ⟨true,[]⟩, err := ⟨true,[]⟩}
    let member := String.intercalate "." ("row" :: first.fields)
    let body := do
      if let some next := child then
        emit t.toSite (["edit.call",next.target,member] ++ names ++ ["value","?"])
      else if let some fmt := packed? then
        let view ← freshSlot "mutbytes"
        emit t.toSite ["view.open",view,member,"start","count","?"]
        emit t.toSite ["bytes.write",view,"offset",fmt,"value","?"]
        emit t.toSite ["drop",view]
      else exchangePath t.toSite member ty tail.toArray names.toArray "value"
      emit t.toSite ["return","ok"]
    let (_,compiled) ← Pass.finish body {cursor := parent.cursor, signature := sig, file := parent.file}
    return compiled.procedureBody (Source.Declaration.worker site name.declaration sig #[])

private def storeResident (t : Token) (root : String) (path : IndexedPath)
    (indices : Array String) (value : String) (packed? : Option String := none) : Compile Bool := do
  let first :: tail := path.steps.toList | return false
  unless residentExchange first.kind (packed?.isSome || !first.fields.isEmpty || !tail.isEmpty) do return false
  let worker ← residentEditor t (if packed?.isSome then "word" else path.ty) first tail packed?
  -- Materialize literals and distinct actuals even if both indices coincide.
  let args ← indices.toList.mapM fun i => do
    let tmp ← freshWord
    emit t.toSite ["set",tmp,i]
    pure tmp
  emit t.toSite (["edit.call",worker.target,root] ++ args ++ [value,"?"])
  emit t.toSite ["clear",value]
  return true

private def assignment (allowUpdate := true) : Compile (Option Token × Expr) := do
  syntaxP (Logical.Updates.writeValue (allowUpdate && (← get).logical.isSome))

/-- Read the old value at the coordinates already evaluated for the write.
    Preserve field tokens and source sites, including the root's projections. -/
private def selectedAt (indices : Array String) : Expr → Nat → Expr
  | .field base f, n => .field (selectedAt indices base n) f
  | .index base site i, n =>
    let idx := if i matches .literal .. then i
      else .name (i.site.token indices[n-1]!)
    .index (selectedAt indices base (n-1)) site idx
  | e, _ => e

private def captureIndices (steps : Array IndexedStep) (later : Option Expr) : Compile (Array String) := do
  let lastEdit ← lastInputEdit steps IndexedStep.index
  let mut indices := #[]
  for step in steps do
    let src ← evaluator.coordinateInput step.index
    let idx ← match later with
      | some rhs => if indices.size < lastEdit then hold step.index src true else holdBefore step.index src rhs
      | none => hold step.index src true
    indices := indices.push idx
  return indices

/-- Capture the resident coordinates before computing the relative offset
    and value. Obtain the editable row only when publishing the field. -/
private def withFieldWriter (t : Token) (source : Expr)
    (prepare : Expr → Compile (FieldWriter → Compile Unit)) : Compile Unit := do
  let selected := residentRoot source
  if let some path ← indexedPath? selected then
    let some (.array count .octet) := (← get).calls.storageType? path.ty
      | problem t "packed fields require an array of u8"
    let root ← resolvePlace t path.base
    let root ← writablePlace (t.toSite.token (".".intercalate (root.root :: root.fields)))
    let indices ← captureIndices path.steps none
    let input := selectedAt indices selected indices.size
    if path.steps[0]?.any (·.kind == "view") then
      if let .window _ site first width := source then
        return ← evaluator.withPackedView input true fun whole _ => do
          let window := Expr.window (.name (site.token whole)) site first width
          evaluator.withPackedView window true fun view op => do
            let put ← prepare (.name (site.token view))
            put (writeField view op)
      let put ← prepare input
      return ← evaluator.withPackedView input true fun view op => put (writeField view op)
    let (input,start,size) ← match source with
      | .window _ site from_ width => do
        let width := windowCount input "" width true
        let (first,n,_) ← Observe.group (windowBounds evaluator.coordinateInput from_ width true {} 1)
        let coord := fun s => s.toNat?.elim (Expr.name (site.token s)) (Expr.literalAt site)
        let window := Expr.window input site (coord first) (coord n)
        evaluator.withPackedView window false fun _ _ => pure ()
        pure (window,first,n)
      | _ => pure (input,"0",toString count)
    let put ← prepare input
    return ← put fun site offset layout bits => do
      let saved ← freshWord
      emit site ["set",saved,bits]
      unless ← storeResident t root path (indices ++ #[start,size,offset]) saved (some (layout.getD "u8")) do
        problem t "expected editable indexed storage"
  -- Open an explicit window before its relative index. A compound
  -- assignment must read and write through that same descriptor.
  if source matches .window .. then
    return ← evaluator.withPackedView source true fun root writeOp => do
      let put ← prepare (.name (t.toSite.token root))
      put (writeField root writeOp)
  -- Delay an implicit loan so the value can read the same storage.
  let put ← prepare source
  evaluator.withPackedView source true fun root op => put (writeField root op)

def fieldSequence : Compile Unit := do
  let action ← take
  let base ← name
  let source := (← get).cursor.placeExpr base
  if action.text == "read" then
    evaluator.withPackedView source false fun root op => sequenceFields (.read root op)
  else
    withFieldWriter base source fun _ => return fun put => sequenceFields (.write put)

/-- Evaluate indices before the right side. Project mutable views or copy enclosing elements
    from their current places and publish inside out, so refusal during
    descent or a nested exchange never publishes a partial element. -/
private def storeIndexed (t : Token) (lhs : Expr) (path : IndexedPath) : Compile Unit := do
  let root ← writablePlace t
  let steps := path.steps
  let target := path.ty
  let (op,rhs) ← assignment
  let (indices,value) ← Observe.group do
    let indices ← captureIndices steps (some rhs)
    let value ← freshSlot target
    let expr := match op with
      | none => rhs
      | some o => .binary o (selectedAt indices lhs indices.size) rhs
    expressionTo value expr
    return (indices,value)
  expect ";"
  if steps[0]?.any (·.kind == "view") then
    accessView t.toSite root target steps (fun i _ => pure indices[i]!) .write value
    emit t.toSite ["clear",value]
    return
  if ← storeResident t root path indices value then return
  exchangePath t.toSite root target steps indices value
  emit t.toSite ["clear",value]

private def writableProjection (lhs : Expr) : Compile Unit := do
  unless lhs matches .field .. | .index .. do return
  if let some path ← hostPath? lhs then
    syntaxP <| Surface.parseError path.root "S_EFFECT"
      s!"'{path.root.text}' borrows read-only host data. Use a host callback to change the original."

/-- Indexed writes use the same bounds/refusal edge as reads. Core owns
    mutability and carrier checking for the selected byte layout. -/
def store (field : Bool) : Compile Unit := do
  let first ← if field then take else name
  let mut t := first
  let cursor := (← get).cursor
  let selected? := cursor.fieldNames[t.text]?.filter (!·.items.isEmpty)
  let mut base := cursor.placeExpr t
  while (← peek).text == "." do
    let part ← peekAt 1
    let target := selectedPath cursor.values? (t.text ++ "." ++ part.text)
    let projected := selectedField (cursor.values?.getD {}) base part
    if !field && (← nameType target).isNone then
      unless (fieldPath projected).1 matches .index .. do break
      if (PackedLayout.parse? part.text true).isSome then break
    discard take
    discard name
    base := projected
    unless (fieldPath base).1 matches .index .. do
      t := {t with text := target}
  if let some path := selected? then
    t := {t with text := ".".intercalate (("#" ++ path.root) :: path.fields)}
  else if field && !((fieldPath base).1 matches .index ..) && (← fixedPacket? base).isNone then
    writableProjection base
    let (op,rhs) ← assignment
    let value := Surface.Parser.updated op base rhs
    let dst ← if op.isSome then assignmentPlace t value else resolve t.text
    unless (← get).outer.isEmpty do captureUse ((dst.splitOn ".").head!) .edit
    expressionTo dst value
    expect ";"
    return
  let layout ← if ← accept "." then some <$> name else pure none
  let endian ← if layout.isSome && (← accept "(") then do
    let order ← syntaxP valueExpression
    expect ")"
    pure (some order)
    else pure none
  let mut lhs := (layout.map (Expr.field base)).getD base
  repeat
    lhs ← syntaxP (scopedValue (Surface.Parser.postfix (← get).cursor.logicalFrame lhs))
    if lhs.indexedMethodCall then break
    let .propagate _ inner := lhs | break
    lhs := inner
  if lhs.indexedMethodCall then
    discard <| expressionValue lhs
    expect ";"
    return
  writableProjection lhs
  -- A real indexed record field takes precedence over a layout name.
  if layout.isNone || selected?.isSome then
    if let some path ← indexedPath? lhs then return ← storeIndexed t lhs path
  let fixed ← fixedPacket? lhs
  let .index parent site index := fixed.getD lhs | problem t "expected an indexed place"
  let (op,rhs) ← assignment endian.isNone
  expect ";"
  let implicitLayout ← cellLayout? parent
  let prepare := fun (src : Expr) (fmt : Option Token) => do
    let layout ← fmt.mapM fun field => do
      let some info := PackedLayout.parse? field.text endian.isSome | problem field "unknown byte layout"
      pure (field,info)
    let (endian,idx,v) ← Observe.group do
      let endian ← endian.mapM fun order => do hold order (← evaluator.wordInput order) (mayEdit index || mayEdit rhs)
      let raw ← holdBefore index (← evaluator.coordinateInput index) rhs
      let idx ← match implicitLayout with
        | none => pure raw
        | some (_,fmt) => cellOffset site fmt.bytes raw
      let mut expr := rhs
      if let some o := op then
        let prior := fmt.map (Expr.field src) |>.getD src
        let position := idx.toNat?.elim (.name (index.site.token idx)) (Expr.literalAt index.site)
        expr := .binary o (.index prior site position) rhs
      let v ← (layout.bind (·.2.precision)).elim (evaluator.wordInput expr) (floatPayload expr)
      return (endian,idx,v)
    return fun (write : FieldWriter) => do
      match layout with
      | some (tag,field) =>
        let access := fun code => write site idx (some code) v
        if let some order := endian then endianAccess tag.toSite field.raw order access
        else access field.raw
      | none => write site idx none v
  let packed := fun (source : Expr) (field : Token) =>
    withFieldWriter t source fun input => prepare input (some field)
  let projected ← byteProjection? parent
  if let some (raw, .bytes) := projected then
    return ← packed raw (site.token "u8")
  if let some (tag,_) := implicitLayout then
    return ← packed ((projected.map Prod.fst).getD parent) tag
  if let .field source field := parent then
    if (source matches .window ..) || layout.isSome || fixed.isSome || projected.isSome then
      return ← packed source field
  unless (placePath parent).isSome do problem t "expected a named view"
  let (root,op) ← viewAccess t .store
  let put ← prepare (.name t) none
  put (writeField root op)

end Vive.Surface.Frame
