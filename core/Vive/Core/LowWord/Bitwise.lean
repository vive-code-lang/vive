-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.LowWord.Rules

namespace Vive.Core.LowWord
open IR (Arg Bin)

theorem bitwise32_fits {a b : UInt64} {l r : Arg} {fits : Arg → Bool} (picked : bitwise32 fits op l r)
    (left : fits l → a.toNat < 2^32) (right : fits r → b.toNat < 2^32) :
    modular op ∧ (op.eval a b).toNat < 2^32 := by
  cases op <;> try contradiction
  case band =>
    refine ⟨rfl,?_⟩
    change (a &&& b).toNat < 2^32
    rw [UInt64.toNat_and]
    rcases Bool.or_eq_true_iff.mp picked with l | r
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (left l)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (right r)
  case bor =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp picked
    exact ⟨rfl, by simpa [IR.Bin.eval,UInt64.toNat_or] using Nat.or_lt_two_pow (left ha) (right hb)⟩
  case xor =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp picked
    exact ⟨rfl, by simpa [IR.Bin.eval,UInt64.toNat_xor] using Nat.xor_lt_two_pow (left ha) (right hb)⟩

end Vive.Core.LowWord
