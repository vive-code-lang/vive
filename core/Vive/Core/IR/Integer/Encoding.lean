-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.Core

theorem intWord_mod (x : Int) : ((intWord x).toNat : Int) = x % 2^64 := by
  change ((x % 2^64).toNat % 2^64 : Nat) = x % 2^64
  omega

/-- Canonical word transport recovers a representable integer. -/
theorem IntRep.decode_intWord (rep : IntRep) (x : Int) (h : rep.lower ≤ x ∧ x ≤ rep.upper) :
    rep.decode (intWord x) = x := by
  have := intWord_mod x
  obtain ⟨s,w⟩ := rep
  cases s <;> cases w <;> simp [IntRep.decode,IntRep.lower,IntRep.upper,IntRep.bits,IR.WordWidth.bits] at h ⊢ <;> omega

end Vive.Core
