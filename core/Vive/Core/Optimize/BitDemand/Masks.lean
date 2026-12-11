-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Plan
import Vive.Core.SSA.WordFacts.Domain

/-! Operand demands and byte windows. The SSA planner and the
    independent audit use the same operand rules. -/
namespace Vive.Core.BitDemand
open SSA.WordFacts
open IR (Bin)

abbrev Mask := UInt64

def shifts (op : Bin) (need : Mask) (amount : Known) : Mask := Id.run do
  if amount.low == amount.high then
    return if op matches .shl then need >>> (amount.low % 64) else need <<< (amount.low % 64)
  let (lo,hi) := if amount.high < 64 then (amount.low.toNat,amount.high.toNat) else (0,63)
  -- All 64 counts fill downward from the highest bit or upward from the lowest.
  if lo == 0 && hi == 63 then return if op matches .shl then through need else need ||| -need
  let mut used : Mask := 0
  for i in [lo:hi+1] do
    used := used ||| (if op matches .shl then need >>> i.toUInt64 else need <<< i.toUInt64)
  return used

/-- Required operand bits for the currently observed result bits.
    `facts a b` describes `b` when refining demand for `a`. -/
@[inline] def operands [Monad m] (facts : α → α → m Known) (f : Bin) (a b : α) (need : Mask) : m (Mask × Mask) :=
  match f with
  | .band => do pure (need &&& ~~~(← facts a b).zeros, need &&& ~~~(← facts b a).zeros)
  | .bor => do pure (need &&& ~~~(← facts a b).ones, need &&& ~~~(← facts b a).ones)
  | .xor => pure (need,need)
  | .shl | .shr => do pure (shifts f need (← facts a b),63)
  | .add | .sub | .mul => pure (through need,through need)
  | _ => pure (all,all)

/-- The smallest half-open interval of byte positions containing all
    observed bits, counting from the low end of the word. -/
def byteSpan? (mask : Mask) (width : Nat) : Option (Nat × Nat) :=
  go width width 0
where
  go : Nat → Nat → Nat → Option (Nat × Nat)
    | 0,first,stop => if first < stop then some (first,stop) else none
    | i+1,first,stop =>
      if (mask >>> (8*i).toUInt64).toUInt8 == 0 then go i first stop
      else go i i (max stop (i+1))

def window? (logical : ByteLayout) (need : Mask) : Option Footprint := do
  let (first,stop) ← byteSpan? need logical.bytes
  -- Narrow to a single native integer load. Reading a three-byte prefix
  -- of a four-byte field would split that load and its vector lanes.
  let layouts := if logical.bigEndian then [.u8,.u16be,.u32be] else [.u8,.u16le,.u32le]
  let smaller : {l : ByteLayout // l.bytes < logical.bytes} ← (layouts : List ByteLayout).findSome? fun l =>
    if h : stop-first ≤ l.bytes ∧ l.bytes < logical.bytes then some ⟨l,h.2⟩ else none
  let low := min first (logical.bytes-smaller.val.bytes)
  have room : low ≤ logical.bytes - smaller.val.bytes := Nat.min_le_right _ _
  have := smaller.property
  let offset := if logical.bigEndian then logical.bytes-low-smaller.val.bytes else low
  return ⟨logical,smaller.val,offset,low*8,by dsimp [offset]; split <;> omega⟩

end Vive.Core.BitDemand
