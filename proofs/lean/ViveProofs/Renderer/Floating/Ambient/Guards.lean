-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Guard
import ViveProofs.Arithmetic.Ambient.Threshold

/-!
# Refusal and publication for an ambient integer cast

The checks operate on unsigned integers. A refusal therefore precedes
the native floating conversion and any floating effect. An accepted
truncation has a finite input and a representable integer part, so its
C integer cast is defined. Incoming narrow operands are canonical in
the full word, including sign extension for int32_t.
-/

namespace ViveProofs.Renderer.Floating.Ambient

open Vive.IEEE Vive.IEEE.Ambient Vive.C.Floating.Ambient
open Arithmetic.Ambient Arithmetic.Floating

private theorem natural (p : Precision) (x : Raw p) :
    x.toNat = encoding p (unpack p x) :=
  (congrArg BitVec.toNat (encode_unpack ..)).symm.trans (encoded_nat (unpack_valid ..))

private theorem interval_limit (p : Precision) (k : IntKind) :
    interval p k = ⟨signWeight p + limit p (bound k true) k.signed, limit p k.power false, signWeight p⟩ := by
  cases k <;> rfl

theorem guard_iff (p : Precision) (k : IntKind) (x : Raw p) :
    (interval p k).rejects x.toNat = false ↔ ∃ z, integral (decode p x) = some z ∧ k.contains z := by
  have valid := unpack_valid p x
  rw [natural p x, interval_limit, decode_eq, ← Arithmetic.Ambient.finite_iff valid]
  generalize unpack p x = v at valid ⊢
  have hi := magnitude_sign valid
  have lo := limit_sign p (power_fits k) false
  have eq : encoding p v = (if v.negative then signWeight p else 0) + magnitude p v := Nat.add_assoc ..
  rw [eq]
  cases v.negative <;>
    simp only [Interval.rejects, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Nat.zero_add,
      show bound k false = k.power from rfl] <;> omega

theorem truncate_iff (p : Precision) (k : IntKind) (x : Raw p) :
    (interval p k).rejects x.toNat = true ↔ truncate? p k x = none := by
  have ok := guard_iff p k x
  cases i : integral (decode p x) with
  | none => simp [i, truncate?] at *; exact ok
  | some z =>
    by_cases h : k.contains z <;> simp [i, h, truncate?] at * <;> exact ok

private theorem compare_word (u v : UInt64) : decide (u > v) = false ↔ u.toNat ≤ v.toNat := by
  simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt]

private theorem unsigned_test (x : UInt64) :
    narrowRejects .u32 x = false ↔ x.toNat < 4294967296 := by
  unfold narrowRejects
  rw [compare_word]
  change x.toNat ≤ 4294967295 ↔ _
  omega

private theorem signed_test (x : UInt64) :
    narrowRejects .i32 x = false ↔ (x.toNat + 2147483648) % 18446744073709551616 < 4294967296 := by
  unfold narrowRejects
  rw [compare_word, UInt64.toNat_add]
  change (x.toNat + 2147483648) % 18446744073709551616 ≤ 4294967295 ↔ _
  omega

theorem narrow_iff (k : IntKind) (x : UInt64) :
    narrowRejects k x = false ↔ k.contains (k.integer x) := by
  have bound := x.toNat_lt
  cases k <;> try simp only [signed_test, unsigned_test]
  all_goals
    simp [narrowRejects, IntKind.contains, IntKind.integer, IntKind.signed, IntKind.power, BitVec.toInt,
      UInt64.toNat_toBitVec] <;> omega

theorem cast_eq (k : IntKind) (x : UInt64) (ok : narrowRejects k x = false) :
    castInteger k x = k.integer x := by
  have valid := (narrow_iff ..).mp ok
  cases k <;> first | rfl | skip
  all_goals
    simp [castInteger, IntKind.contains, IntKind.integer, IntKind.signed, IntKind.power,
      BitVec.toInt, BitVec.toNat_setWidth, UInt64.toNat_toBitVec] at valid ⊢
    omega

theorem operand_eq (k : IntKind) (x : UInt64) :
    (if narrowRejects k x then none else some (castInteger k x)) = k.operand? x := by
  cases h : narrowRejects k x <;> simp [IntKind.operand?, ← narrow_iff, h]
  exact cast_eq k x h

end ViveProofs.Renderer.Floating.Ambient
