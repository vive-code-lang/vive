-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import ViveProofs.Arithmetic.Representation

/-! Integer conversions for the scalar C target. -/

set_option maxRecDepth 4096

namespace ViveProofs.Renderer
open Vive.C.Scalar Vive.Core Arithmetic

local macro "cases_rep " r:ident : tactic =>
  `(tactic| (obtain ⟨signed, width⟩ := $r; cases signed <;> cases width))

theorem boolean_convert (n : Int) : CType.boolean.convert n = if n = 0 then 0 else 1 := rfl

theorem boolean_fits (n : Int) : CType.boolean.Fits n ↔ n = 0 ∨ n = 1 := by
  change (0 ≤ n ∧ n ≤ 1) ↔ _
  omega

theorem boolean_promotes : CType.boolean.promote = .int := rfl

theorem convert_range (t : CType) (n : Int) : t.Fits (t.convert n) := by
  cases t with
  | fixed r => exact represent_range r n
  | wide | uwide | boolean =>
    simp [CType.Fits, CType.lower, CType.upper, CType.convert, CType.bits, CType.signed]
    all_goals (try split) <;> omega

theorem convert_id {t : CType} (h : t.Fits n) : t.convert n = n := by
  cases t with
  | fixed r => exact represent_id r n h
  | wide | uwide | boolean =>
    simp [CType.Fits, CType.lower, CType.upper, CType.convert, CType.bits, CType.signed] at h ⊢
    all_goals (try split) <;> omega

theorem convert_eq_iff (t : CType) (n : Int) : t.convert n = n ↔ t.Fits n :=
  ⟨fun eq => eq ▸ convert_range t n, convert_id⟩

theorem fits_fixed (r : IntRep) (n : Int) : (CType.fixed r).Fits n ↔ InRange r n := Iff.rfl

theorem fits_zero (t : CType) : t.Fits 0 := by
  cases t with
  | fixed r => cases_rep r <;> decide
  | wide | uwide | boolean => decide

theorem fits_promote {r : IntRep} (h : InRange r n) : (CType.fixed r).promote.Fits n := by
  cases_rep r <;>
    simp [CType.Fits, CType.promote, CType.lower, CType.upper, CType.bits, CType.signed,
      IntRep.lower, IntRep.upper, IntRep.bits, IR.WordWidth.bits, InRange] at h ⊢ <;> omega

theorem range_limits (r : IntRep) : CType.i64.lower ≤ r.lower ∧ r.upper ≤ CType.u64.upper := by
  cases_rep r <;> decide

theorem wide_limits (r : IntRep) : CType.wide.lower ≤ r.lower ∧ r.upper ≤ CType.wide.upper := by
  cases_rep r <;> decide

theorem fit_wide {r : IntRep} (h : InRange r n) : CType.wide.Fits n :=
  ⟨Int.le_trans (wide_limits r).1 h.1, Int.le_trans h.2 (wide_limits r).2⟩

theorem signed_limits {r : IntRep} (h : r.signed) :
    r.lower < 0 ∧ r.upper ≤ CType.i64.upper ∧ (CType.fixed r).promote.Fits (-1) := by
  cases_rep r <;> first | contradiction | decide

theorem fit_signed {r : IntRep} (s : r.signed) (h : InRange r n) : CType.i64.Fits n :=
  ⟨Int.le_trans (range_limits r).1 h.1, Int.le_trans h.2 (signed_limits s).2.1⟩

theorem bits_bound (r : IntRep) : r.bits ≤ 64 ∧ r.bits ≤ (CType.fixed r).promote.bits := by
  cases_rep r <;> decide

theorem common_self (t : CType) : t.common t = t.promote := by simp [CType.common]

theorem common_int (t : CType) : t.common .int = t.promote := by
  cases t with
  | fixed r => cases_rep r <;> decide
  | wide | uwide | boolean => decide

theorem common_cond (t : CType) : CType.int.common t.promote = t.promote := by
  cases t with
  | fixed r => cases_rep r <;> decide
  | wide | uwide | boolean => decide

theorem common_signed {r : IntRep} (s : r.signed) : (CType.fixed r).common .i64 = .i64 := by
  cases_rep r <;> first | contradiction | decide

theorem common_wide (t : CType) : CType.wide.common t = if t = .uwide then .uwide else .wide := by
  cases t with
  | fixed r => cases_rep r <;> decide
  | wide | uwide | boolean => decide

theorem u64_convert (n : Int) : CType.u64.convert n = (intWord n).toNat := by
  rw [encode_nat]
  change n % (2^64) = ↑(n % (2^64)).toNat
  omega

theorem u64_pattern (n : Int) : CType.u64.pattern n = (intWord n).toNat := (encode_nat n).symm

theorem unsigned_fits (t : CType) (unsigned : t.signed = false) {n : Nat} (lt : n < 2^t.bits) : t.Fits n := by
  have bound := Int.ofNat_lt.mpr lt
  rw [Int.natCast_pow] at bound
  change (n : Int) < 2^t.bits at bound
  simp only [CType.Fits, CType.lower, CType.upper, CType.pow2, unsigned, Bool.false_eq_true, if_false]
  omega

theorem pattern_of_lt (t : CType) {n : Nat} (lt : n < 2^t.bits) : t.pattern n = n := by
  unfold CType.pattern CType.pow2
  rw [show (2 : Int)^t.bits = ↑(2^t.bits : Nat) from (Int.natCast_pow 2 _).symm]
  exact Nat.mod_eq_of_lt lt

theorem int_literal {k : Nat} (h : k ≤ 64) : 0 ≤ (k : Int) ∧ (k : Int) ≤ CType.int.upper := by
  have upper : CType.int.upper = 2147483647 := rfl
  omega

theorem u64_literal {k : Nat} (h : k ≤ 64) : CType.u64.Fits k :=
  unsigned_fits .u64 rfl (by change k < 2^64; omega)

end ViveProofs.Renderer
