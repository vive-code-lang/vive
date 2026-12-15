-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Binding
import Vive.Surface.Frame.Expressions.Scalar

/-! Capture scalar values and window coordinates before later operands can edit their sources. -/

namespace Vive.Surface.Frame

@[inline] def inputSlot (value : Compile String) (later := true) :=
  InputEdits.capture (State.localSlots <$> get) value later

/-- Read a saved coordinate in its physical slot. Place aliases keep this
    slot under a private key even when an inner declaration shadows it. -/
def savedCoordinate (s : State) (site : Site) (slot : String) : Expr :=
  if let some n := slot.toNat? then .literalAt site n
  else
    let key := if s.path slot == slot then slot else "#" ++ slot
    .name (site.forwarded key)

/-- Revisit the selection without evaluating an index a second time. -/
def capturedParent (s : State) (indices : Array String) (e : Expr) := visit e indices.size
where
  visit : Expr → Nat → Expr
    | .field base f, n => .field (visit base n) f
    | .index base site i, n =>
      .index (visit base (n-1)) site (savedCoordinate s i.site indices[n-1]!)
    | e, _ => e

/-- Preserve a scalar read across later edits to its place. -/
def hold (e : Expr) (slot : String × Bool) : Compile String := Observe.read slot.1 do
  let (src,later) := slot
  unless later do return src
  let some ty ← placeType src | return src
  unless (← get).isScalar ty do return src
  let dst ← freshSlot ty
  emit e.site [if (← get).shapes.isWord ty then "set" else "dup",dst,src]
  return dst

namespace Expressions

def editedOperands (backing? : Option InputEdits.Backing) (indexed : Bool)
    (t : Token) (args : Array Expr) : Compile (List (Option String)) := do
  if indexed then
    if (← (← get).calls.orderedLayout? declaredByteType? (.call t args)).isSome then return []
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
  s.shapes.editsInput s.calls.nominals e callAt bound

def editsStorage (resident : Bool) (src index : Expr) : Compile Bool := do
  unless ← editsInput index do return false
  let s ← get
  let backing : InputEdits.Backing := ⟨s.calls, s.shapes.placeType? s.types, none⟩
  InputEdits.affects s.path backing s.isScalar resident editedOperands src index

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
def holdBefore (e : Expr) (slot : String × Bool) (next : Expr) : Compile String := do
  unless slot.2 do return ← hold e slot
  let src := slot.1
  if let .unary op item := next then
    if op.text == "move" then
      let (_,moved,_) ← transfer op item
      return ← hold e (src,Text.before src '.' == Text.before moved '.')
  hold e (src,← editsStorage false e next)

/-- A named parent retains its lexical aliases. An indexed parent already
    has a resident loan, so its indices must not be evaluated again. -/
def windowCount (parent : Expr) (resident : String) (count : Expr) (captured := false) : Expr :=
  let end_ := count.windowEnd?
  if end_.getD count matches .name {text := "..", ..} then
    let base := if captured || (placePath parent).isSome then parent else .name (count.site.token resident)
    let len := Expr.field base (count.site.token "len")
    if end_.isSome then .windowEnd (count.site.token "..") len else len
  else count

abbrev WindowCaptures := Std.HashMap (String × Nat) String

/-- Until a cut changes, adjacent windows share its snapshot and stride. -/
def windowBounds (eval : Expr → Compile String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) (stride : Nat) (endpoint := false) : Compile (String × String × WindowCaptures) := do
  let mut saved := saved
  let mut bounds := #[]
  let mut scales := #[]
  for (e,keep) in [(first,later || mayEdit count),(count,later)] do
    let state ← get
    let key := cutPlace? e state.path (fun x => state.types[x]?.any state.shapes.fixedInteger)
    let prior := key.bind fun x => saved[(x,1)]?
    let value ← prior.elim (eval (e.windowEnd?.getD e)) pure
    let src ← if e.windowEnd?.isSome then
        intervalLimit e bounds[0]! value endpoint
          (fun op x y => emit e.site [op,x,y,"?"]) (fun t x y => arithmetic t x y)
      else pure value
    if mayEdit e then saved := {}
    else if let some k := key then saved := saved.insert (k,1) value
    let mut bound := src
    if let some copy := saved[(src,1)]? then bound := copy
    else if copyCut keep key value src then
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
