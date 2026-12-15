-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IntegerBounds
import Vive.IEEE.Truncation

/-!
# Integer endpoints of ambient conversions

A signed operand arrives as a sign-extended word. Converting a finite
floating operand to an integer discards its fractional magnitude toward
zero. Admission checks the resulting mathematical integer in the
destination interval. Successful transport uses the low 64 bits.
-/

namespace Vive.IEEE.Ambient

inductive IntKind where
  | i32 | u32 | i64 | u64
  deriving DecidableEq, Repr, Inhabited

namespace IntKind

@[inline] def signed : IntKind → Bool
  | .i32 | .i64 => true
  | .u32 | .u64 => false

/-- A signed integer uses one representation bit for the sign. -/
@[inline] def power : IntKind → Nat
  | .i32 => 31
  | .u32 => 32
  | .i64 => 63
  | .u64 => 64

def contains (k : IntKind) (n : Int) : Prop :=
  let limit := Core.IntegerBounds.pow2 k.power
  (if k.signed then -limit else 0) ≤ n ∧ n < limit

instance (k : IntKind) (n : Int) : Decidable (k.contains n) := inferInstanceAs (Decidable (_ ∧ _))

def integer (k : IntKind) (x : UInt64) : Int :=
  if k.signed then x.toBitVec.toInt else x.toNat

def operand? (k : IntKind) (x : UInt64) : Option Int :=
  let n := k.integer x
  if k.contains n then some n else none

end IntKind

def wire (n : Int) : UInt64 := n.toInt64.toUInt64

/-- Discard the fractional magnitude of (−1)^s × m × 2^e. -/
def whole (m : Nat) (e : Int) := (m <<< e.toNat) >>> (-e).toNat

def integral : Number → Option Int
  | .finite s m e => some (if s then -(whole m e : Int) else whole m e)
  | .nan .. | .infinity _ => none

def truncate? (p : Precision) (k : IntKind) (x : Raw p) : Option UInt64 := do
  let z ← integral (decode p x)
  if k.contains z then some (wire z) else none

end Vive.IEEE.Ambient
