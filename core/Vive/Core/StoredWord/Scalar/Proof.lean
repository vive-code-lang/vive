-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWord.Scalar
import Vive.Core.WordProductBounds

/-! Bounds for word arithmetic, independent of operand storage and control flow. -/
namespace Vive.Core.StoredWord
open IR

theorem word_le_max (x : UInt64) : x.toNat ≤ wordMax :=
  Nat.le_of_lt_succ x.toNat_lt

theorem encode_bound (h : n ≤ cap) (wide : n ≤ wordMax) : n ≤ decode (encode cap) := by
  unfold encode
  split <;> assumption

private theorem width_fits (n : Nat) : n < 2^(width n) := by
  by_cases zero : n = 0
  · simp [width,zero]
  · simpa [width,zero] using (Nat.lt_log2_self (n := n))

/-- A transfer needs only bounds and the identity of literal operands. This
    applies equally to words read from a frame or from a checked expression. -/
theorem binaryUpper_sound {x y : UInt64} {fn : Bin} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (left : ∀ k, l = some k → k = x) (right : ∀ k, r = some k → k = y) :
    (fn.eval x y).toNat ≤ binaryUpper fn l r a b := by
  have wide := word_le_max (fn.eval x y)
  let bits := width (max a b)
  have xbits : x.toNat < 2^bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans hx (Nat.le_max_left ..)) (width_fits _)
  have ybits : y.toNat < 2^bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans hy (Nat.le_max_right ..)) (width_fits _)
  cases fn with
  | band =>
    change (x &&& y).toNat ≤ min _ _
    rw [UInt64.toNat_and]
    exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hx,Nat.le_trans Nat.and_le_right hy⟩
  | bor =>
    simp only [binaryUpper,Nat.shiftLeft_eq,Nat.one_mul]
    split
    · exact wide
    change (x ||| y).toNat ≤ 2^bits - 1
    rw [UInt64.toNat_or]
    have h := Nat.or_lt_two_pow xbits ybits
    omega
  | xor =>
    simp only [binaryUpper,Nat.shiftLeft_eq,Nat.one_mul]
    split
    · exact wide
    change (x ^^^ y).toNat ≤ 2^bits - 1
    rw [UInt64.toNat_xor]
    have h := Nat.xor_lt_two_pow xbits ybits
    omega
  | add =>
    apply Nat.le_min.mpr ⟨wide,?_⟩
    change (x+y).toNat ≤ _
    rw [UInt64.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hx hy)
  | mul =>
    apply Nat.le_min.mpr ⟨wide,?_⟩
    change (x*y).toNat ≤ _
    rw [UInt64.toNat_mul]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)
  | shl =>
    cases r with
    | none => exact wide
    | some k =>
      cases right k rfl
      apply Nat.le_min.mpr ⟨wide,?_⟩
      simp only [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod,Nat.shiftLeft_eq]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_right _ hx)
  | shr =>
    cases r with
    | none =>
      change (x >>> (y % 64)).toNat ≤ _
      rw [UInt64.toNat_shiftRight]
      exact Nat.le_trans (Nat.shiftRight_le ..) hx
    | some k =>
      cases right k rfl
      simp only [binaryUpper,IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.reduceToNat,
        Nat.mod_mod,Nat.shiftRight_eq_div_pow]
      exact WordProducts.div_mono hx
  | order => simp only [IR.Bin.eval,binaryUpper]; split <;> first | decide | (split <;> decide)
  | sub =>
    cases l with
    | none => exact wide
    | some k =>
      cases left k rfl
      simp only [binaryUpper]
      split
      · rename_i noWrap
        change (x-y).toNat ≤ _
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hy noWrap))]
        exact Nat.le_trans (Nat.sub_le ..) hx
      · exact wide
  | mulHi =>
    rw [WordProducts.high_eq]
    exact WordProducts.div_mono (Nat.mul_le_mul hx hy)
  | ashr | lanes => exact wide

theorem le_ceiling (h : w.toNat ≤ n) : w ≤ ceiling n := by
  apply UInt64.le_iff_toNat_le.mpr
  have fits : min n wordMax < 2^64 := Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide)
  simpa [ceiling, Nat.mod_eq_of_lt fits] using
    (Nat.le_min.mpr ⟨h,word_le_max w⟩ : w.toNat ≤ min n wordMax)

end Vive.Core.StoredWord
