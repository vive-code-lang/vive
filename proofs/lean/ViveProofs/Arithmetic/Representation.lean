-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

/-!
# VC-001 · Fixed integer representation

Core's integer evaluator carries each operand in a 64-bit word. The
specification reads the low bits at the declared width and gives the
sign bit negative weight for a signed representation.
-/

namespace ViveProofs.Arithmetic
open Vive.Core

abbrev InRange (r : IntRep) (n : Int) : Prop := r.lower ≤ n ∧ n ≤ r.upper

/-- The unsigned bit pattern at the declared width. -/
def pattern (r : IntRep) (n : Int) : Nat := (n % 2 ^ r.bits).toNat

/-- Interpret the low bits of an integer in the declared representation. -/
def represent (r : IntRep) (n : Int) : Int :=
  let low := n % 2 ^ r.bits
  if r.signed ∧ 2 ^ (r.bits - 1) ≤ low then low - 2 ^ r.bits else low

private theorem represent_offset (r : IntRep) (n : Int) :
    represent r n = (n - r.lower) % 2 ^ r.bits + r.lower := by
  obtain ⟨signed, width⟩ := r
  cases signed <;> cases width <;>
    simp [represent, IntRep.lower, IntRep.bits, IR.WordWidth.bits] <;> omega

theorem decode_eq (r : IntRep) (x : UInt64) :
    r.decode x = represent r (Int.ofNat x.toNat) :=
  (represent_offset r _).symm

theorem encode_nat (n : Int) : (intWord n).toNat = (n % 2 ^ 64).toNat := by
  simp [intWord]
  omega

/-- Passing through a 64-bit word preserves the low bits at every supported width. -/
private theorem low_encode (r : IntRep) (n : Int) :
    Int.ofNat (intWord n).toNat % 2 ^ r.bits = n % 2 ^ r.bits := by
  have divides : (2 ^ r.bits : Int) ∣ 2 ^ 64 := by
    unfold IntRep.bits
    cases r.width <;> decide
  rw [encode_nat]
  have low : Int.ofNat (n % 2 ^ 64).toNat = n % 2 ^ 64 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [low, Int.emod_emod_of_dvd n divides]

theorem decode_encode (r : IntRep) (n : Int) :
    r.decode (intWord n) = represent r n := by
  simp only [decode_eq, represent, low_encode]

private theorem upper_eq (r : IntRep) : r.upper = r.lower + 2 ^ r.bits - 1 := by
  obtain ⟨signed, width⟩ := r
  cases signed <;> cases width <;> decide

theorem represent_range (r : IntRep) (n : Int) : InRange r (represent r n) := by
  rw [InRange, represent_offset, upper_eq]
  have positive : 0 < (2 : Int) ^ r.bits := Int.pow_pos (by decide)
  have := Int.emod_nonneg (n - r.lower) (Int.ne_of_gt positive)
  have := Int.emod_lt_of_pos (n - r.lower) positive
  constructor <;> omega

theorem represent_id (r : IntRep) (n : Int) (h : InRange r n) : represent r n = n := by
  rw [InRange, upper_eq] at h
  rw [represent_offset, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem decode_exact (r : IntRep) (n : Int) (h : InRange r n) :
    r.decode (intWord n) = n := by
  rw [decode_encode, represent_id r n h]

/-! Applying the Boolean operations to the transport words gives the same
integer as applying them to the declared-width operand patterns. -/

private theorem ofNat_low (n width : Nat) :
    Int.ofNat (n % 2 ^ width) = Int.ofNat n % 2 ^ width := by
  simp [Int.natCast_pow]

private theorem pattern_encode (r : IntRep) (n : Int) :
    (intWord n).toNat % 2 ^ r.bits = pattern r n := by
  rw [pattern, ← low_encode, ← ofNat_low]
  rfl

private theorem represent_truncated (r : IntRep) (n : Nat) :
    represent r (Int.ofNat n) = represent r (Int.ofNat (n % 2 ^ r.bits)) := by
  simp only [represent, ofNat_low, Int.emod_emod]

theorem represent_and (r : IntRep) (a b : Int) :
    represent r (Int.ofNat (intWord a &&& intWord b).toNat) =
      represent r (Int.ofNat (pattern r a &&& pattern r b)) := by
  rw [UInt64.toNat_and, represent_truncated, Nat.and_mod_two_pow, pattern_encode, pattern_encode]

theorem represent_or (r : IntRep) (a b : Int) :
    represent r (Int.ofNat (intWord a ||| intWord b).toNat) =
      represent r (Int.ofNat (pattern r a ||| pattern r b)) := by
  rw [UInt64.toNat_or, represent_truncated, Nat.or_mod_two_pow, pattern_encode, pattern_encode]

theorem represent_xor (r : IntRep) (a b : Int) :
    represent r (Int.ofNat (intWord a ^^^ intWord b).toNat) =
      represent r (Int.ofNat (pattern r a ^^^ pattern r b)) := by
  rw [UInt64.toNat_xor, represent_truncated, Nat.xor_mod_two_pow, pattern_encode, pattern_encode]

/-- Advancing a cursor below a representable exclusive bound cannot wrap. -/
theorem increment_below {i bound : UInt64} (h : i < bound) : (i+1).toNat = i.toNat+1 := by
  have lt := UInt64.lt_iff_toNat_lt.mp h
  have hi := UInt64.toNat_lt bound
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

end ViveProofs.Arithmetic
