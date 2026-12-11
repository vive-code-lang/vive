-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Masks
import Vive.Core.SSA.WordFacts.Meaning

/-! Agreement on the observed bits of a pair of logical and physical words. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

export SSA.WordFacts (all bit)

theorem past (x : UInt64) (hi : 64 ≤ i) : bit x i = false := BitVec.getLsbD_ge _ _ hi

theorem inside (hit : bit x i) : i < 64 := SSA.WordFacts.bit_in hit

@[simp] theorem zero (i : Nat) : bit 0 i = false := by simp [bit]
@[simp] theorem full (i : Nat) : bit all i = decide (i < 64) := BitVec.getLsbD_allOnes
@[simp] theorem band (a b : UInt64) : bit (a &&& b) i = (bit a i && bit b i) := SSA.WordFacts.bit_and ..
@[simp] theorem bor (a b : UInt64) : bit (a ||| b) i = (bit a i || bit b i) := SSA.WordFacts.bit_or ..
@[simp] theorem xor (a b : UInt64) : bit (a ^^^ b) i = (bit a i ^^ bit b i) := SSA.WordFacts.bit_xor ..
@[simp] theorem bnot (a : UInt64) : bit (~~~a) i = (decide (i < 64) && !bit a i) := SSA.WordFacts.bit_not ..

theorem shr (a b : UInt64) : bit (a >>> b) i = bit a (b.toNat%64+i) := by
  change (a.toBitVec >>> (b.toNat % 64)).getLsbD i = _
  exact BitVec.getLsbD_ushiftRight _ _ _

theorem shl (a b : UInt64) : bit (a <<< b) i =
    (decide (i < 64) && !decide (i < b.toNat%64) && bit a (i-b.toNat%64)) := by
  change (a.toBitVec <<< (b.toNat % 64)).getLsbD i = _
  exact BitVec.getLsbD_shiftLeft _ _

theorem ext (h : ∀ i, i < 64 → bit a i = bit b i) : a = b :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq h)

def Agrees (mask a b : UInt64) := a &&& mask = b &&& mask

theorem Agrees.refl : Agrees mask x x := rfl

theorem Agrees.at (h : Agrees mask x y) (observed : bit mask i) : bit x i = bit y i := by
  simpa [observed] using congrArg (bit · i) h

theorem agrees (same : ∀ i, bit mask i → bit x i = bit y i) : Agrees mask x y := by
  apply ext
  intro i _
  by_cases hit : bit mask i
  · simp [same i hit]
  · simp [hit]

@[simp] theorem complete : Agrees all x y ↔ x = y := by
  change x &&& -1 = y &&& -1 ↔ _
  simp

@[simp] theorem empty : Agrees 0 x y := by simp [Agrees]

/-- Every requested bit occurs in the second mask. -/
def Within (need mask : UInt64) := need &&& mask = need
instance (need mask) : Decidable (Within need mask) := inferInstanceAs (Decidable (_ = _))

theorem Within.at (h : Within need mask) (hit : bit need i) : bit mask i := by
  simpa [hit] using congrArg (bit · i) h

theorem Within.refl : Within m m := by simp [Within]

theorem Within.total : Within m all := by change m &&& -1 = m; simp

theorem Within.left : Within m (m ||| n) := by
  apply ext; intro i _; simp; exact Or.inl

theorem Within.right : Within n (m ||| n) := by
  apply ext; intro i _; simp; exact Or.inr

theorem Within.trans (a : Within x y) (b : Within y z) : Within x z := by
  unfold Within at *
  calc x &&& z = (x &&& y) &&& z := by rw [a]
       _ = x := by rw [UInt64.and_assoc,b,a]

theorem Within.zero : Within 0 m := by simp [Within]

theorem Agrees.restrict (h : Agrees mask x y) (subset : Within need mask) : Agrees need x y :=
  agrees (fun _ hit => h.at (subset.at hit))

end ViveProofs.Optimization.BitDemand
