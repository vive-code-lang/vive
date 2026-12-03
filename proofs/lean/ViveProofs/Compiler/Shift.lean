-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.Semantics

/-!
# Checked shifts in the native plan

The count check precedes both the computation and the destination write.
An accepted count survives the mask in each C expression. The left shift
constructs a factor in an unsigned 64-bit word before invoking checked
multiplication. The right shift rounds down and fits the representation.
-/

namespace ViveProofs.Compiler
open Vive.Core Vive.Core.Native.Integer Arithmetic

private theorem bits_le (r : IntRep) : r.bits ≤ 64 := by
  unfold IntRep.bits
  cases r.width <;> decide

private theorem count_eq {r : IntRep} (valid : 0 ≤ b ∧ b < (r.bits : Int)) :
    (intWord b).toNat = b.toNat := by
  have small := bits_le r
  rw [encode_nat, Int.emod_eq_of_lt valid.1 (by omega)]

private theorem count_guard (d : IntDomain) (s : Stage) (a b : Int) (hb : InRange d.rep b) :
    run ⟨d.rep, d, .count d.rep.bits, s⟩ a b =
      if 0 ≤ b ∧ b < (d.rep.bits : Int) then finish d (compute s d.rep d.rep a b) else .refused := by
  simp [run, rejects, ← shift_valid d.rep b hb]
  split <;> split <;> first | rfl | omega

private theorem scale_eq {r : IntRep} (valid : 0 ≤ b ∧ b < (r.bits : Int)) :
    operand (.scale 63) a b = some (2 ^ b.toNat) := by
  have width := bits_le r
  have bound : b.toNat < 64 := by omega
  have fit : (2 : Nat) ^ b.toNat < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) bound
  have mask : (intWord b &&& (63 : Nat).toUInt64).toNat = b.toNat := by
    rw [UInt64.toNat_and, count_eq valid]
    exact (Nat.and_two_pow_sub_one_eq_mod b.toNat 6).trans (Nat.mod_eq_of_lt bound)
  simp only [operand, mask, bound, ↓reduceIte, UInt64.toNat_shiftLeft, UInt64.reduceToNat,
    Nat.mod_eq_of_lt bound, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit, Int.natCast_pow]
  rfl

private theorem width_mask (r : IntRep) (k : Nat) : k &&& (r.bits - 1) = k % r.bits := by
  unfold IntRep.bits
  cases r.width
  case u8 => exact Nat.and_two_pow_sub_one_eq_mod k 3
  case u16 => exact Nat.and_two_pow_sub_one_eq_mod k 4
  case u32 => exact Nat.and_two_pow_sub_one_eq_mod k 5
  case u64 => exact Nat.and_two_pow_sub_one_eq_mod k 6

private theorem right_fits (r : IntRep) (a : Int) (k : Nat) (ha : InRange r a) :
    InRange r (a / 2 ^ k) := by
  have zero : InRange r 0 := by
    obtain ⟨signed, width⟩ := r
    cases signed <;> cases width <;> decide
  have pow : 0 < (2 : Int) ^ k := Int.pow_pos (by decide)
  by_cases h : 0 ≤ a
  · exact ⟨Int.le_trans zero.1 (Int.ediv_nonneg h (Int.le_of_lt pow)),
      Int.le_trans (Int.ediv_le_self _ h) ha.2⟩
  · have le := Int.natAbs_ediv_le_natAbs a (2 ^ k)
    have neg := Int.ediv_neg_of_neg_of_pos (Int.lt_of_not_ge h) pow
    unfold InRange at *
    omega

/-- A bad count refuses before the unsigned shift. Otherwise the builtin
    and the refinement admit exactly the mathematical product. -/
theorem shiftLeft_correct (d : IntDomain) (a b : Int) (hd : Representable d)
    (_ha : InRange d.rep a) (hb : InRange d.rep b) :
    run ⟨d.rep, d, .count d.rep.bits, .overflow .mul .left (.scale 63)⟩ a b =
      outcome (if 0 ≤ b ∧ b < (d.rep.bits : Int) then checked d (a * 2 ^ b.toNat) else none) := by
  rw [count_guard d _ a b hb]
  split
  · rename_i valid
    rw [compute, scale_eq valid]
    exact finish_overflow hd _
  · rfl

/-- The masked count stays below the source width. The native arithmetic
    shift computes the floor quotient and the refinement decides the exit. -/
theorem shiftRight_correct (d : IntDomain) (a b : Int) (_hd : Representable d)
    (ha : InRange d.rep a) (hb : InRange d.rep b) :
    run ⟨d.rep, d, .count d.rep.bits, .shiftRight (d.rep.bits - 1)⟩ a b =
      outcome (if 0 ≤ b ∧ b < (d.rep.bits : Int) then checked d (a / 2 ^ b.toNat) else none) := by
  rw [count_guard d _ a b hb]
  split
  · rename_i valid
    have bound : b.toNat < d.rep.bits := by omega
    have fit := right_fits d.rep a b.toNat ha
    have floor : a >>> b.toNat = a / 2 ^ b.toNat := by
      rw [Int.shiftRight_eq_div_pow, Int.natCast_pow]
      rfl
    simp only [compute, count_eq valid, width_mask, Nat.mod_eq_of_lt bound,
      bound, ↓reduceIte, floor, represent_id _ _ fit]
    exact finish_value fit
  · rfl

end ViveProofs.Compiler
