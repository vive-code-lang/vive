-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Arithmetic

/-! Truncation commutes with promotions, unsigned carriers and
    bitwise C operations at the declared integer width. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Arithmetic
open Vive.C.Scalar (CType)

private theorem divides (h : n ≤ m) : (2 : Int)^n ∣ 2^m := by
  have eq : (2:Nat)^m = 2^n * 2^(m-n) := by rw [←Nat.pow_add,show n + (m-n) = m by omega]
  exact ⟨2^(m-n),by simpa [Int.natCast_pow] using congrArg Int.ofNat eq⟩

theorem representation (r : IntRep) (n : Int) : (CType.fixed r).convert n = represent r n := rfl

theorem congruent (r : IntRep) (h : a % 2^r.bits = b % 2^r.bits) : represent r a = represent r b := by
  simp only [represent,h]

theorem residue (r : IntRep) (n : Int) (h : width ≤ r.bits) :
    represent r n % 2^width = n % 2^width := by
  have d := divides h
  have two := Int.emod_eq_zero_of_dvd d
  have drop := Int.emod_emod_of_dvd n d
  simp only [represent]
  split
  · rw [Int.sub_emod,two,Int.sub_zero,Int.emod_emod,drop]
  · exact drop

theorem narrow (r wide : IntRep) (n : Int) (len : r.bits ≤ wide.bits) :
    represent r (represent wide n) = represent r n :=
  congruent r (residue wide n len)

/-- The conversion through the unsigned carrier used for arithmetic
    cannot change the bits selected at any fixed width. -/
theorem via_word (t : IntRep) (n : Int) : (CType.fixed t).convert (CType.u64.convert n) = represent t n :=
  narrow t ⟨false,.u64⟩ n (bits_bound t).1

def promotion (r : IntRep) : IntRep := if r.bits < 32 then ⟨true,.u32⟩ else r

theorem promote (r : IntRep) : (CType.fixed r).promote = .fixed (promotion r) := by
  unfold CType.promote promotion
  change (if r.bits < 32 then _ else _) = _
  split <;> rfl

theorem promoted_bits (r : IntRep) : r.bits ≤ (promotion r).bits := by
  have size := (bits_bound r).2
  rw [promote] at size
  exact size

private theorem truncate (r wide : IntRep) (len : r.bits ≤ wide.bits) (n : Int) :
    pattern wide n % 2^r.bits = pattern r n := by
  have mag : (↑(pattern wide n % 2^r.bits) : Int) = n % 2^r.bits := by
    have pos : 0 < (2 : Int)^wide.bits := Int.pow_pos (by decide)
    rw [Int.ofNat_emod,Int.natCast_pow,pattern,Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
    exact Int.emod_emod_of_dvd n (divides len)
  exact congrArg Int.toNat mag

private theorem cut (r : IntRep) (n : Nat) : represent r n = represent r (↑(n % 2^r.bits) : Int) := by
  apply congruent
  simp [Int.natCast_pow]

/-- Under a binary operation commuting with low-bit selection,
    C integer promotion preserves the mathematical bitwise result. -/
theorem bitwise (r : IntRep) (a b : Int) (f : Nat → Nat → Nat)
    (law : ∀ x y n, f x y % 2^n = f (x%2^n) (y%2^n)) :
    let t := (CType.fixed r).promote
    (CType.fixed r).convert (t.convert (f (t.pattern a) (t.pattern b))) =
      represent r (f (pattern r a) (pattern r b)) := by
  dsimp only
  rw [promote,representation,representation,narrow _ _ _ (promoted_bits r)]
  change represent r (f (pattern (promotion r) a) (pattern (promotion r) b)) = _
  rw [cut,law,truncate _ _ (promoted_bits r),truncate _ _ (promoted_bits r)]

theorem mask_mod (r : IntRep) (b : Int) : masked b (r.bits-1) = (b % (r.bits : Int)).toNat := by
  rw [←shift_count]
  unfold masked
  have width : ∃ k, r.bits = 2^k := by
    obtain ⟨_,w⟩ := r
    cases w
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
  obtain ⟨k,size⟩ := width
  rw [size,Nat.and_two_pow_sub_one_eq_mod]

theorem count_valid (r : IntRep) (b : Int) : r.bits - 1 < 64 ∧ masked b (r.bits - 1) < r.bits := by
  have pos : 0 < r.bits := by unfold IntRep.bits; cases r.width <;> decide
  have hi := (bits_bound r).1
  unfold masked
  exact ⟨by omega,Nat.lt_of_le_of_lt Nat.and_le_right (by omega)⟩

end ViveProofs.Renderer.Plain
