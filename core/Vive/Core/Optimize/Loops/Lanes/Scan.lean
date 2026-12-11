-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Transfer

/-! Recognize a loop-carried value used in a store. A packed prefix
computes every update, including the carry passed to the next group. -/
namespace Vive.Core.Loops.Lanes

inductive PrefixInput where
  | direct
  | negated
  | biased (bias : Value)
  | predicate (rule : Value)
  | constant (value : UInt64)

inductive PrefixOutput where
  | extrema (key result : Value)
  | bitwise (mask : Value)
  | modular (input : PrefixInput) (result : Value) (startsWithInput : Bool)

/-- An inclusive prefix feeds the only store. Its independent input
    precedes the update; its consumer has only the updated key and
    invariant words. The native group guards the word inputs at entry. -/
structure StoredPrefix where
  site : Nat
  slot : Nat
  op : Combine
  src : Span
  dst : Span
  output : PrefixOutput

/-- A stored carry can use a packed network or execute consecutive
    fitted cells in source order. -/
inductive PrefixPlan where
  | packed (scan : StoredPrefix)
  | ordered

def PrefixPlan.sharedPublication : PrefixPlan → Bool
  | .packed scan => (scan.output matches .modular (.predicate _) .. | .modular (.constant _) ..)
  | .ordered => true

/-- A packed bitwise scan consumes one cell, combines it with its previous
    state and stores the new cell, optionally XORed with an invariant word.
    Only the final store test may depend on the carried state. -/
private def Body.bitwiseMask? (body : Body) (cursors : Array Nat)
    (r : Reduction) (site : Nat) (stored : Value) (layout : ByteLayout) : Option Value := do
  let .term i := r.value | none
  guard (body.terms[i]! matches .read _)
  let mask ← if stored == .term site then pure (.literal 0) else do
      let .term j := stored | none
      let .binary .xor a b := body.terms[j]! | none
      (Value.term site).other? a b
  let invariant (terms : Array Bool) : Value → Bool
    | .literal _ => true
    | .input k => !cursors.contains k && k != r.slot
    | .term j => terms[j]!
  let mut terms := #[]
  for t in body.terms do
    match t with
    | .read _ => terms := terms.push false
    | .binary op a b =>
      -- The scalar mask keeps all 64 bits, so the vector shift bounds
      -- do not apply. Use the same binary operators.
      terms := terms.push (prefixBinary op 0 0 && invariant terms a && invariant terms b)
    | _ => return ← none
  guard (invariant terms mask && body.tests.all fun t => t.left == stored && t.acceptsUpper layout.maxValue.toNat)
  return mask

def Body.storedPrefix? (body : Body) (cursors : Array Nat)
    (r : Reduction) (site : Nat) : Option StoredPrefix := do
  let [src] := body.reads.toList | none
  let [(dst,stored)] := body.fields.toList | none
  guard (!body.readsAfterStore && body.windows.isEmpty && !body.ambient && dst.contiguous)
  if r.op.isBitwise then
    guard (src.layout == dst.layout && src.contiguous && (src.layout matches .u8 | .u16le | .u32le))
    let mask ← body.bitwiseMask? cursors r site stored dst.layout
    return ⟨site,r.slot,r.op,src,dst,.bitwise mask⟩
  guard (r.op == .greatest || r.op == .least)
  guard (src.layout == .u32le && (src.contiguous || src.descending) && dst.layout == .u32le)
  -- Wrapping arithmetic agrees in the low 32 bits. Comparisons,
  -- right shifts and the carried/stored values need the full word.
  let maxInput := fun (_ : Nat) => UInt32.size - 1
  let bounds := body.upperWith maxInput
  let upper := fun (v : Value) => v.boundWith bounds maxInput
  let small := fun v => decide (upper v < UInt32.size)
  let valid (terms : Array Bool) (before : Bool) : Value → Bool
    | Value.literal x => decide (x.toNat < UInt32.size)
    | .term j => terms[j]! && (before || decide (site ≤ j))
    | .input slot => !cursors.contains slot && slot != r.slot
  let mut terms := #[]
  for (t,i) in body.terms.toList.zipIdx do
    if t.changesFPStatus then return ← none
    if i == site then
      guard (valid terms true r.value && small r.value)
      terms := terms.push true
    else
      let before := decide (i < site)
      let supported := match t with
        | .read _ => before
        | .binary op x y => prefixBinary op (upper x) (upper y)
        | .select test .. => small test.left && small test.right
        | _ => false
      terms := terms.push (supported && t.operands.all (valid terms before))
  guard (valid terms false stored && small stored)
  guard (body.tests.all fun t => valid terms true t.left && t.acceptsUpper (upper t.left))
  return ⟨site,r.slot,r.op,src,dst,.extrema r.value stored⟩

/-- A common XOR bias orders the carried word and the input. The
    comparison can select their source words or decode its selected key. -/
private def Body.orderedCarry? (body : Body) (carry : Value) (slot : Nat)
    (strip : Value → Value) : Option (Combine × Value) := do
  let operand := fun v =>
    let v := strip v
    if v == .input slot || (body.node? v matches some (.read _)) then some v else none
  let keyed := fun v => do
    if let some raw := operand v then return (raw,Value.literal 0)
    let .binary .xor a b ← body.node? v | none
    if let some raw := operand a then return (raw,b)
    return (← operand b,a)
  let (chosen,decode) := match body.node? (strip carry) with
    | some (.binary .xor l r) =>
      if body.node? l matches some (.select ..) then (l,some r) else (r,some l)
    | _ => (strip carry,none)
  let .select test yes no ← body.node? chosen | none
  let (l,bias) ← keyed test.left
  let (r,mask) ← keyed test.right
  guard (((l == .input slot) != (r == .input slot)) && mask == bias)
  let kind ← if let some decoded := decode then do
    guard (bias == decoded)
    test.extremum? yes no
  else ({test with left := l, right := r} : Test).extremum? (strip yes) (strip no)
  return (kind,bias)

private def Body.stableBias (body : Body) (bias : Value) (cursors : Array Nat) (slot : Nat) : Bool := Id.run do
  let stable := fun | Value.input j => j != slot && !cursors.contains j | _ => true
  if !stable bias then return false
  let used := body.liveTerms [bias] false
  for i in [:used.size] do
    if !used[i]! then continue
    let .binary op x y := body.terms[i]! | return false
    if !prefixBinary op 0 0 || !stable x || !stable y then return false
  return true

/-- A two-state update may inspect the current cell and its incoming
    state. Its comparison operands fit the source width, and the
    recurrence produces a canonical boolean. -/
def Body.isPredicate (body : Body) (rule : Value) (slot : Nat)
    (layout : ByteLayout) (cursors : Array Nat) : Bool := Id.run do
  let bits := layout.bytes * 8
  let top := layout.maxValue.toNat
  let limit := fun i => if i == slot then top else UInt64.size - 1
  let bounds := body.upperWith limit
  let upper := fun (v : Value) => v.boundWith bounds limit
  if upper rule > 1 then return false
  let used := body.liveTerms [rule] false
  for i in [:used.size] do
    unless used[i]! do continue
    let t := body.terms[i]!
    let ok := match t with
      | .read _ => true
      | .binary .shl _ b => decide (upper b < bits)
      | .binary .shr a b => decide (upper a ≤ top ∧ upper b < bits)
      | .binary op _ _ => (Combine.forScan? op).isSome
      | .select test .. => decide (upper test.left ≤ top ∧ upper test.right ≤ top)
      | _ => false
    if !ok then return false
    for v in t.operands do
      if let .input k := v then
        if cursors.contains k then return false
  return true

/-- A variable shift depends on the previous cell and this cell's count.
    Once the helper's selector is fixed, keep the typed rule in order. -/
private def Body.usesVariableShift (body : Body) (carry : Value) : Bool := Id.run do
  let used := body.liveTerms [carry] false
  for i in [:used.size] do
    if used[i]! then
      match body.terms[i]! with
      | .binary .shl _ b | .binary .shr _ b | .binary (.ashr _) _ b =>
        if b.literal?.isNone then return true
      | _ => pure ()
  return false

def Body.modularPrefix? (body : Body) (cursors : Array Nat)
    (slot site ordinal : Nat) (helperSelected : Bool) : Option PrefixPlan := do
  let [src] := body.reads.toList | none
  let [(dst,stored)] := body.fields.toList | none
  guard (!body.readsAfterStore && body.windows.isEmpty && !body.ambient && !body.terms.any Term.changesFPStatus)
  guard (dst.contiguous && src.contiguous && src.layout == dst.layout &&
    (src.layout matches .u8 | .u16le | .u32le | .u64le))
  -- A source that starts at ordinal zero can use the first input as
  -- its initial key. Later laps use the ordinary recurrence.
  let (carry,initial) := match body.terms[site]! with
    | .select test yes no =>
      if test.ordinalZero ordinal then
        if test.takeTrue then (no,some yes) else (yes,some no)
      else (Value.term site,none)
    | _ => (.term site,none)
  let mask := Value.literal src.layout.maxValue
  let strip := fun v => match body.node? v with
    | some (.binary .band l r) => (mask.other? l r).getD v
    | _ => v
  guard (initial.all fun v => body.node? (strip v) matches some (.read _))
  let narrow : Option (Combine × PrefixInput) := do
    if let some (join,bias) := body.orderedCarry? carry slot strip then
      guard (body.stableBias bias cursors slot)
      return (join,.biased bias)
    -- The carry itself must narrow, including its final writeback.
    let merged := strip carry
    guard (merged != carry || src.layout == .u64le)
    let .binary op x y ← body.node? merged | none
    let join ← Combine.forScan? op
    let x := strip x
    let y := strip y
    guard (!(op matches .sub) || x == .input slot)
    let arg ← (Value.input slot).other? x y
    if let .literal v := arg then return (join,.constant (if op matches .sub then -v else v))
    guard (body.node? arg matches some (.read _))
    pure (join,if op matches .sub then .negated else .direct)
  let packed := narrow <|> (do
    guard (body.isPredicate carry slot src.layout cursors)
    return (.xor,.predicate carry))
  guard (packed.isSome || (helperSelected && body.usesVariableShift carry))
  guard (body.fittedMap (Thunk.mk fun _ => body.upperBounds))
  let used := body.liveTerms [stored] false (some site)
  guard used[site]!
  for i in [:used.size] do
    if i == site || !used[i]! then continue
    let t := body.terms[i]!
    match t with
    | .binary code .. => guard (Combine.forScan? code).isSome
    | .select cond .. =>
      guard (cond.left matches .input _ | .literal _)
      guard (cond.right matches .input _ | .literal _)
    | _ => return ← none
    for value in t.operands do
      if let .input j := value then guard (j != slot && !cursors.contains j)
  if let some (op,input) := packed then
    return .packed ⟨site,slot,op,src,dst,.modular input stored initial.isSome⟩
  return .ordered

end Vive.Core.Loops.Lanes
