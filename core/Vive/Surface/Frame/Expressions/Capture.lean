-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Binding
import Vive.Surface.Frame.Expressions.Scalar

/-! Capture scalar values and window coordinates before later operands can edit their sources. -/

namespace Vive.Surface.Frame

/-- A plain scalar name still denotes its place. Read it now when
    evaluating a later operand could write that place. Compound values
    already have temporary storage. Edit, move and loan operands retain
    their identity across evaluation of the other arguments. -/
private def namesScalar : Expr → Bool
  | .name t => !t.isDecimal
  | .window (.field _ {text := "bits", ..}) _ (.literal {text := "..", ..} 0) (.literal _ 64) => true
  | .field .. => true
  | .propagate _ e => namesScalar e
  | .call n _ => n.text == "Word" || n.text == "word"
  | _ => false

private def snapshot (e : Expr) (src : String) (later : Bool) : Compile String := do
  unless later && namesScalar e do return src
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
    | return InputEdits.unresolved (← get).shapes t args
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
  if s.logical.isSome then s.shapes.editsInput e callTarget bound else pure (mayEdit e)

def editsStorage (resident : Bool) (src index : Expr) : Compile Bool := do
  unless ← editsInput index do return false
  let s ← get
  let backing : InputEdits.Backing := ⟨s.calls, s.shapes.placeType? s.types⟩
  InputEdits.affects s.path backing s.isScalar resident (editedOperands (some backing)) src index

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
  hold e src (← editsInput next)

/-- A named parent retains its lexical aliases. An indexed parent already
    has a resident loan, so its indices must not be evaluated again. -/
def windowCount (parent : Expr) (resident : String) (count : Expr) (captured := false) : Expr :=
  let end_ := count.windowEnd?
  if end_.getD count matches .name {text := "..", ..} then
    let base := if captured || (placePath parent).isSome then parent else .name (count.site.token resident)
    let len := Expr.field base (count.site.token "len")
    if end_.isSome then .windowEnd (count.site.token "..") len else len
  else count

/-- Preserve a shared cut or literal length for disjoint loans. -/
private def intervalLength (site : Site) (first stop : String) : Compile String := do
  if first == "0" then return stop
  if let some lo := first.toNat? then
    if let some hi := stop.toNat? then
      if lo ≤ hi && hi ≤ wordMax then return toString (hi - lo)
  emit site ["le",first,stop,"?"]
  arithmetic (site.token "-%") stop first

abbrev WindowCaptures := Std.HashMap (String × Nat) String

/-- Adjacent windows must share the captured cut, including its stride.
    Any editing operand between them ends that sharing. -/
def windowBounds (eval : Expr → Compile String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) (stride : Nat) : Compile (String × String × WindowCaptures) := do
  let mut saved := saved
  let mut bounds := #[]
  let mut scales := #[]
  for (e,keep) in [(first,later || mayEdit count),(count,later)] do
    let src ← if let some stop := e.windowEnd? then do
      intervalLength e.site bounds[0]! (← eval stop)
    else eval e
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

def windowActual (eval : Expr → Compile String) (root : String) (first count : Expr)
    (later : Bool) (saved : WindowCaptures) : Compile (String × WindowCaptures) := do
  let stride := (← cellFormat? (← nameType root)).elim 1 (·.layout.bytes)
  let (a,n,next) ← windowBounds eval first count later saved stride
  return (root ++ "[" ++ a ++ "," ++ n ++ "]",next)

end Expressions

end Vive.Surface.Frame
