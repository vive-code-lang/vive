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

theorem IntDomain.octet_bounds (b : UInt8) :
    octet.rep.lower ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ octet.rep.upper := by
  have small := b.toNat_lt
  change 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 255
  omega

theorem IntDomain.contains_octet (b : UInt8) : octet.contains b.toNat := by
  simpa only [contains, Bool.and_eq_true, decide_eq_true_eq] using octet_bounds b

theorem intWord_octet (b : UInt8) : intWord b.toNat = b.toUInt64 := by
  rw [← UInt8.toNat_toUInt64 b, ← IntDomain.decode_word]
  exact IntRep.encode_decode64 false _

theorem IntDomain.decode_octet (b : UInt8) : octet.rep.decode b.toUInt64 = (b.toNat : Int) := by
  rw [← intWord_octet]
  exact IntRep.decode_intWord _ _ (octet_bounds b)

end Vive.Core
