-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Model

/-! Bit-level alignment on the supported 64-bit pointer ABI. The
padding from a masked unsigned negation is strictly shorter than
one alignment unit and places the payload on its boundary. -/
namespace Vive.C.Resources.Aligned

def Alignment (a : UInt64) := ∃ k, k < 64 ∧ a.toNat = 2^k

theorem Alignment.positive (ok : Alignment a) : 0 < a.toNat := by
  obtain ⟨k,_,eq⟩ := ok
  rw [eq]
  exact Nat.pow_pos (by decide)

theorem Alignment.small (ok : Alignment a) : a.toNat ≤ 2^63 := by
  obtain ⟨k,h,eq⟩ := ok
  rw [eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Alignment.divides (ok : Alignment a) : a.toNat ∣ 2^64 := by
  obtain ⟨k,h,eq⟩ := ok
  rw [eq]
  exact Nat.pow_dvd_pow 2 (by omega)

def padding (start align : UInt64) := (-start) &&& (align-1)

theorem pad (ok : Alignment a) (x : UInt64) :
    (padding x a).toNat = (2^64-x.toNat) % a.toNat := by
  have nz := ok.positive
  have enough : (1 : UInt64) ≤ a := UInt64.le_iff_toNat_le.mpr nz
  rw [padding,UInt64.toNat_and,UInt64.toNat_neg,UInt64.toNat_sub_of_le _ _ enough]
  change ((2^64-x.toNat) % 2^64) &&& (a.toNat-1) = _
  have divides := ok.divides
  obtain ⟨k,_,eq⟩ := ok
  rw [eq,Nat.and_two_pow_sub_one_eq_mod,←eq]
  exact Nat.mod_mod_of_dvd _ divides

theorem alignment (ok : Alignment a) (x : UInt64) :
    (padding x a).toNat < a.toNat ∧ (x.toNat+(padding x a).toNat) % a.toNat = 0 := by
  rw [pad ok]
  refine ⟨Nat.mod_lt _ ok.positive,?_⟩
  rw [Nat.add_mod_mod]
  have top := UInt64.toNat_lt x
  rw [show x.toNat+(2^64-x.toNat)=2^64 by omega]
  exact Nat.mod_eq_zero_of_dvd ok.divides

end Vive.C.Resources.Aligned
