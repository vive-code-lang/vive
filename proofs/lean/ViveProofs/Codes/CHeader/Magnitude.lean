-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Conversion

namespace ViveProofs.Codes.CHeader

open Vive.IEEE Arithmetic.Floating

/-- A nonzero coefficient shifted above the highest bit of the other
    coefficient cannot be equal. This keeps the comparison bounded by
    the size of the significands for arbitrary decimal exponents. -/
private def shifted (n k m : Nat) : Bool :=
  if n = 0 then m == 0 else if k ≤ m.log2 then n * 2^k == m else false

private theorem shifted_iff : shifted n k m ↔ n * 2^k = m := by
  unfold shifted
  split
  · rename_i zero
    simp only [zero,Nat.zero_mul,beq_iff_eq]; exact eq_comm
  · rename_i positive
    split
    · simp
    · rename_i big
      have top := Nat.lt_log2_self (n := m)
      have mid := Nat.pow_le_pow_right (n := 2) (by decide) (show m.log2+1 ≤ k by omega)
      have lo := Nat.mul_le_mul_right (2^k) (show 1 ≤ n by omega)
      simp only [Nat.one_mul] at lo
      simp only [Bool.false_eq_true,false_iff]
      omega

private def magnitude (n : Nat) (t : Int) (m : Nat) (u : Int) : Bool :=
  if t ≤ u then shifted m (u-t).toNat n else shifted n (t-u).toNat m

private theorem magnitude_iff : magnitude n t m u ↔ Same n 1 t m 1 u := by
  unfold magnitude Same
  split
  · simp only [shifted_iff,show (t-u).toNat = 0 by omega,Nat.mul_one,Nat.pow_zero]; exact eq_comm
  · simp [shifted_iff,show (u-t).toNat = 0 by omega]

/-- Exact equality to the dyadic number encoded by the declared bits,
    with the sign kept even at zero. Infinity carries just the sign. -/
def Represents (x y : Number) : Prop :=
  match x,y with
  | .finite s n t,.finite z m u => s = z ∧ Same n 1 t m 1 u
  | .infinity s,.infinity z => s = z
  | _,_ => False

def represents (x y : Number) : Bool :=
  match x,y with
  | .finite s n t,.finite z m u => s == z && magnitude n t m u
  | .infinity s,.infinity z => s == z
  | _,_ => false

theorem represents_iff : represents x y ↔ Represents x y := by
  cases x <;> cases y <;> simp [Represents,represents,magnitude_iff]

def stored (p : Precision) : Number → Raw p
  | .finite s n t => pack p s n 1 t
  | .infinity s => infinity p s
  | .nan .. => quietNaN p

theorem Represents.bits {bits : Raw p} (h : Represents x (decode p bits)) : stored p x = bits := by
  cases x <;> cases raw : decode p bits <;> simp only [raw,Represents] at h
  · obtain ⟨rfl,eq⟩ := h
    exact (eq.pack_eq (by decide) (by decide)).trans (pack_decoded raw)
  · subst_vars
    exact decode_inj ((decode_infinity ..).trans raw.symm)

end ViveProofs.Codes.CHeader
