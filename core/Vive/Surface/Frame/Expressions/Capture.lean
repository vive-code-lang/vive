-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Binding
import Vive.Surface.Frame.Expressions.Scalar

/-! Capture scalar values and window coordinates before later operands can edit their sources. -/

namespace Vive.Surface.Frame

/-- A plain scalar name still denotes its place. Read it now when
    evaluating a later operand could write that place. Compound values
    already have temporary storage. Edit, move and loan operands retain
    their identity across evaluation of the other arguments. -/
private def snapshot (e : Expr) (src : String) (later : Bool) : Compile String := do
  unless later do return src
  let s ← get
  unless ← s.shapes.namesScalar s.calls.nominals callTarget e do return src
  let some ty ← placeType src | return src
  unless (← get).isScalar ty do return src
  let dst ← freshSlot ty
  emit e.site [if (← get).shapes.isWord ty then "set" else "dup",dst,src]
  return dst

def hold (e : Expr) (src : String) (later : Bool) : Compile String :=
  Observe.read src (snapshot e src later)

namespace Expressions

def editedOperands (backing? : Option InputEdits.Backing)
    (t : Token) (args : Array Expr) : Compile (List (Option String)) := do
  let some call ← resolveCall? t args
    | return InputEdits.unresolved (← get).shapes (← get).calls.nominals t args
  -- An intrinsic can use the spelling of a worker with a different
  -- signature. Only a valid application can edit its named inputs.
  let s ← get
  let .ok inputs _ := call.operands s | return [none]
  let captures := (s.localCalls[call.target.text]?.map (·.actuals)).getD []
  return InputEdits.targets backing? s.path call.callee inputs.toList captures

/-- A scalar actual needs a snapshot only before an editing operand.
    Looking up a conversion also records the negative call observation. -/
private def editsInput (e : Expr) : Compile Bool := do
  let s ← get
  let bound := fun target => do
    if s.localCalls.contains target then return true
    hasCall target
  s.shapes.editsInput s.calls.nominals e callTarget bound

def editsStorage (resident : Bool) (src index : Expr) : Compile Bool := do
  unless ← editsInput index do return false
  let s ← get
  let backing : InputEdits.Backing := ⟨s.calls, s.shapes.placeType? s.types, none⟩
  -- A packed order selector can look like an unresolved method here.
  -- Keep the earlier read when the probe cannot rule out an edit.
  try InputEdits.affects s.path backing s.isScalar resident editedOperands src index
  catch _ => return true

/-- An operand before the last possible edit must be read early.
    Index zero has no predecessor, so it also represents no later edits. -/
@[inline] def lastInputEdit (xs : Array α) (input : α → Expr)
    (edits : Expr → Compile Bool := editsInput) : Compile Nat := do
  for h : j in [1:xs.size] do
    have : 1 ≤ j ∧ j < xs.size := ⟨h.1, h.2.1⟩
    let i := xs.size - j
    if ← edits (input xs[i]) then return i
  return 0

/-- A move into a temporary vacates only its source. Keeping unrelated
    indices in place preserves the connection between a load and an edit. -/
def holdBefore (e : Expr) (src : String) (next : Expr) : Compile String := do
  if let .unary op item := next then
    if op.text == "move" then
      let (_,moved,_) ← transfer op item
      return ← hold e src ((src.splitOn ".").head? == (moved.splitOn ".").head?)
  hold e src (← editsStorage false e next)

/-- A named parent retains its lexical aliases. An indexed parent already
    has a resident loan, so its indices must not be evaluated again. -/
def windowCount (parent : Expr) (resident : String) (count : Expr) (captured := false) : Expr :=
  let end_ := count.windowEnd?
  if end_.getD count matches .name {text := "..", ..} then
    let base := if captured || (placePath parent).isSome then parent else .name (count.site.token resident)
    let len := Expr.field base (count.site.token "len")
    if end_.isSome then .windowEnd (count.site.token "..") len else len
  else count

/-- Paired children use the ordered exclusive end. Other loans use the length. -/
private def intervalLimit (site : Site) (first stop : String) (inclusive endpoint : Bool) : Compile String := do
  if let (some a,some b) := (first.toNat?,stop.toNat?) then
    let last := b + inclusive.toNat
    if a ≤ b && last ≤ wordMax then return toString (if endpoint then last else last - a)
  if first != "0" then emit site ["le",first,stop,"?"]
  let last ← if inclusive then do
      emit site ["lt",stop,toString wordMax,"?"]
      arithmetic (site.token "+%") stop "1"
    else pure stop
  if endpoint || first == "0" then return last
  arithmetic (site.token "-%") last first

abbrev WindowCaptures := Std.HashMap (String × Nat) String

/-- Reading a fixed-width coordinate converts it to a fresh word. The
    same named cut needs one shared conversion up to the next edit. -/
private def coordinate (eval : Expr → Compile String) (e : Expr) (saved : WindowCaptures) :
    Compile (String × WindowCaptures) := do
  let .name n := e | return (← eval e, saved)
  let st ← get
  let place := st.path n.text
  unless st.types[place]?.any st.shapes.fixedInteger do return (← eval e, saved)
  if let some cast := saved[(place,1)]? then return (cast, saved)
  let cast ← eval e
  return (cast, saved.insert (place,1) cast)

/-- Adjacent windows must share the captured cut, including its stride.
    Any editing operand between them ends that sharing. -/
def windowBounds (eval : Expr → Compile String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) (stride : Nat) (endpoint := false) : Compile (String × String × WindowCaptures) := do
  let mut saved := saved
  let mut bounds := #[]
  let mut scales := #[]
  for (e,keep) in [(first,later || mayEdit count),(count,later)] do
    let (value,next) ← coordinate eval (e.windowEnd?.getD e) saved
    saved := next
    let src ← if e.windowEnd?.isSome then intervalLimit e.site bounds[0]! value e.inclusiveEnd endpoint
      else pure value
    if mayEdit e then saved := {}
    let mut bound := src
    if keep && src.toNat?.isNone then
      if let some copy := saved[(src,1)]? then bound := copy
      else
        bound ← Observe.read src do
          let dst ← freshWord
          emit e.site ["set",dst,src]
          return dst
        saved := saved.insert (src,1) bound
    else bound ← Observe.read src (pure src)
    bounds := bounds.push bound
    -- If the count edits the cut, the earlier captured offset is still
    -- valid for this window. Later windows must see the edit.
    if stride != 1 then scales := scales.push (e.site,saved[(bound,stride)]?)
  -- Evaluate both user operands before the checked byte conversion.
  for ((site,known),i) in scales.zipIdx do
    let key := (bounds[i]!,stride)
    if let some offset := known then bounds := bounds.set! i offset
    else
      let offset ← cellOffset site stride key.1
      bounds := bounds.set! i offset
      if key.1.toNat?.isNone then saved := saved.insert key offset
  return (bounds[0]!,bounds[1]!,saved)

def windowCoordinates (eval : Expr → Compile String) (root : String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) (endpoint := false) : Compile (String × String × WindowCaptures) := do
  let stride := (← cellFormat? (← nameType root)).elim 1 (·.layout.bytes)
  windowBounds eval first count later saved stride endpoint

end Expressions

end Vive.Surface.Frame
