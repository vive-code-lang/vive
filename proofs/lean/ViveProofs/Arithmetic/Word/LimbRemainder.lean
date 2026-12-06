-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! One step of unsigned long division in radix `B = 2^32`.
For a divisor with `n ≥ 2` limbs, `S = B^(n-2)`. After normalization,
`d` holds the top two limbs of the divisor `D`, and `H` the top two
of the trial dividend `T` in `n+1` limbs. The high bit of `d` is set,
so `d ≥ B^2/2 ≥ 2*B`. Normalization preserves the quotient by
`Nat.mul_div_mul_right`. -/
namespace ViveProofs.Arithmetic.Word.LimbRemainder

/-- The divider only runs when the rounded numerator gives a single digit. -/
theorem clipped {B H d : Nat} (radix : 0 < B) (pos : 0 < d) :
    (if H < d then (H*B+B-1)/d else B-1) = min (B-1) ((H*B+B-1)/d) := by
  split
  next small =>
    have below : (H*B+B-1)/d < B := (Nat.div_lt_iff_lt_mul pos).mpr (by
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt small)
      rw [Nat.succ_mul,Nat.mul_comm d] at h
      omega)
    omega
  next overflow =>
    have above : B ≤ (H*B+B-1)/d := (Nat.le_div_iff_mul_le pos).mpr (by
      have h := Nat.mul_le_mul_right B (Nat.le_of_not_gt overflow)
      rw [Nat.mul_comm d] at h
      omega)
    omega

/-- Two normalized leading limbs bound the next digit to within one. -/
theorem estimate {B S d D H T q : Nat} (s : 0 < S) (large : 2*B ≤ d)
    (dl : d*S ≤ D) (du : D < (d+1)*S)
    (tl : H*B*S ≤ T) (tu : T < (H+1)*B*S)
    (ql : q*D ≤ T) (qu : T < (q+1)*D) (digit : q < B) :
    let k := if H < d then (H*B+B-1)/d else B-1
    q ≤ k ∧ k ≤ q+1 := by
  have pos : 0 < d := by omega
  rw [clipped (by omega : 0 < B) pos]
  have lo : q*d < (H+1)*B := (Nat.mul_lt_mul_right s).mp (by
    rw [Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q dl) (Nat.lt_of_le_of_lt ql tu))
  have hi : H*B < (q+1)*(d+1) := (Nat.mul_lt_mul_right s).mp (by
    rw [Nat.mul_assoc (q+1)]
    exact Nat.lt_of_le_of_lt tl (Nat.lt_of_lt_of_le qu (Nat.mul_le_mul_left _ (Nat.le_of_lt du))))
  have lower : q ≤ (H*B+B-1)/d := (Nat.le_div_iff_mul_le pos).mpr (by
    simp only [Nat.add_mul,Nat.one_mul] at lo
    omega)
  have upper : (H*B+B-1)/d < q+2 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hi ⊢
    omega)
  omega

/-- For the original divisor `D`, let `M = B^n` be the place above its top limb.
    Adding `k` times the complement, including the initial carry `k`,
    computes `T + k*(M-D)`. Its high limb tells whether to add `D` back. -/
theorem add_back {D T M k : Nat} (pos : 0 < D) (fits : D < M)
    (lo : T/D ≤ k) (hi : k ≤ T/D+1) :
    let sum := T + k*(M-D)
    (if sum / M = k then sum % M else (sum % M + D) % M) = T % D := by
  let q := T/D
  let r := T%D
  have rem : r < D := Nat.mod_lt _ pos
  have size : 0 < M := by omega
  have total : T = q*D+r := by simpa [q,r,Nat.mul_comm] using (Nat.div_add_mod T D).symm
  have base : T + q*(M-D) = M*q+r := by
    calc
      _ = q*D + q*(M-D) + r := by omega
      _ = M*q+r := by rw [← Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt fits),Nat.mul_comm]
  dsimp only
  rcases (show k = q ∨ k = q+1 by omega) with same | extra
  · rw [same,base,Nat.mul_add_div size,Nat.div_eq_of_lt (by omega : r < M),Nat.add_zero,if_pos rfl,
        Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : r < M)]
  · have digit : T + k*(M-D) = M*q+(r+(M-D)) := by
      rw [extra,Nat.add_mul,Nat.one_mul,← Nat.add_assoc,base,Nat.add_assoc]
    have low : r+(M-D) < M := by omega
    rw [digit,Nat.mul_add_div size,Nat.div_eq_of_lt low,Nat.add_zero,if_neg (by omega : q ≠ k),
        Nat.mul_add_mod,Nat.mod_eq_of_lt low,show r+(M-D)+D = r+M by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : r < M)]

end ViveProofs.Arithmetic.Word.LimbRemainder
