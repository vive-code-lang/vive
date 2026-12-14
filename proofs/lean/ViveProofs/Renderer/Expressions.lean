-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.Core.Native.ScalarC.Checked
import ViveProofs.Renderer.Values

/-! C operands, integer constants and comparison guards. -/

namespace ViveProofs.Renderer
open Vive.Core Arithmetic
open Vive.C.Scalar
open Native.ScalarC (constant minusOne)

abbrev Eval (get : Lookup) (x : Expr) (ty : CType) (n : Int) :=
  x.eval get = some ⟨ty,n⟩

abbrev Test (get : Lookup) (x : Expr) (b : Bool) := x.eval get = some (truth b)

variable {get : Lookup} {r : IntRep} {t dst : CType} {k : Nat}

theorem eval_cast (h : Eval get x src n) (t : CType) : Eval get (.cast t x) t (t.convert n) := by
  unfold Eval at *
  rw [Expr.eval, h]
  rfl

theorem eval_cast_eq (h : Eval get x src n) (fit : dst.Fits n) : Eval get (.cast dst x) dst n := by
  simpa only [convert_id fit] using eval_cast h dst

theorem eval_binary (op : Binary) (hx : Eval get x t a) (hy : Eval get y u b) :
    (Expr.binary op x y).eval get = binary op ⟨t,a⟩ ⟨u,b⟩ := by
  unfold Eval at hx hy
  rw [Expr.eval, hx, hy]
  rfl

theorem eval_unary (op : Unary) (hx : Eval get x t a) :
    (Expr.unary op x).eval get = unary op ⟨t,a⟩ := by
  unfold Eval at hx
  rw [Expr.eval, hx]
  rfl

theorem arithmetic_fit (h : t.Fits n) : arithmetic t n = some ⟨t,n⟩ := by
  simp [arithmetic, h, converted, convert_id h]

theorem eval_literal (bounds : 0 ≤ n ∧ n ≤ t.upper) : Eval get (.literal t n) t n := by
  simp only [Eval, Expr.eval, if_pos bounds]

theorem eval_zero : Eval get (.literal .int 0) .int 0 := rfl
theorem eval_one : Eval get (.literal .int 1) .int 1 := rfl
theorem eval_minus_one : Eval get minusOne .int (-1) := rfl

def constantType (n : Int) := if n < 0 then CType.i64 else CType.u64

@[simp] private theorem constantType_word (n : Int) : constantType n ≠ .uwide := by
  unfold constantType
  split <;> simp

/-- Evaluate the full C spelling of a bound, including the two signed
    arithmetic operations used to express the minimum signed integer. -/
theorem eval_constant (lo : CType.i64.lower ≤ n) (hi : n ≤ CType.u64.upper) :
    Eval get (constant n) (constantType n) n := by
  by_cases neg : n < 0
  · simp only [constant, constantType, neg, ↓reduceIte]
    have range : CType.i64.Fits n := by
      have h := fits_zero .i64
      constructor <;> omega
    have offset : CType.i64.Fits (n+1) := by
      have h := fits_zero .i64
      constructor <;> omega
    have limit : CType.i64.lower = -CType.i64.upper - 1 := by decide
    have lit : Eval get (.literal .i64 (-n-1)) .i64 (-n-1) := eval_literal (by omega)
    have negative : Eval get (.unary .negate (.literal .i64 (-n-1))) .i64 (n+1) := by
      unfold Eval
      rw [eval_unary .negate lit]
      change arithmetic .i64 (-(-n-1)) = _
      rw [show -(-n-1) = n+1 by omega, arithmetic_fit offset]
    unfold Eval
    rw [eval_binary .sub negative eval_one]
    change arithmetic .i64 (CType.i64.convert (n+1) - CType.i64.convert 1) = _
    rw [convert_id offset, show CType.i64.convert 1 = 1 by decide,
      show n+1-1 = n by omega, arithmetic_fit range]
  · simp only [constant, constantType, neg, ↓reduceIte]
    exact eval_literal ⟨by omega, hi⟩

theorem eval_and (hx : Test get x a) (hy : Test get y b) :
    Test get (.andAlso x y) (a && b) := by
  unfold Test at *
  rw [Expr.eval, hx, hy]
  cases a <;> cases b <;> rfl

theorem eval_or (hx : Test get x a) (hy : Test get y b) :
    Test get (.orElse x y) (a || b) := by
  unfold Test at *
  rw [Expr.eval, hx, hy]
  cases a <;> cases b <;> rfl

theorem eval_is_zero (hx : Eval get x (.fixed r) a) (ha : InRange r a) :
    Test get (.binary .eq x (.literal .int 0)) (a == 0) := by
  unfold Test
  rw [eval_binary .eq hx eval_zero]
  simp [binary, common_int, convert_id (fits_promote ha), convert_id (fits_zero _)]

theorem eval_is_neg_one (s : r.signed) (hx : Eval get x (.fixed r) a) (ha : InRange r a) :
    Test get (.binary .eq x minusOne) (a == -1) := by
  unfold Test
  rw [eval_binary .eq hx eval_minus_one]
  simp [binary, common_int, convert_id (fits_promote ha), convert_id (signed_limits s).2.2]

theorem eval_is_min (s : r.signed) (hx : Eval get x (.fixed r) a) (ha : InRange r a) :
    Test get (.binary .eq x (constant r.lower)) (a == r.lower) := by
  have low : InRange r r.lower := ⟨Int.le_refl _, Int.le_trans ha.1 ha.2⟩
  have lit := eval_constant (get := get) (range_limits r).1 (Int.le_trans low.2 (range_limits r).2)
  rw [constantType, if_pos (signed_limits s).1] at lit
  unfold Test
  rw [eval_binary .eq hx lit]
  simp [binary, common_signed s, convert_id (fit_signed s ha), convert_id (fit_signed s low)]

theorem eval_limit (hx : Eval get x t b) (h : k ≤ 64) :
    Test get (.binary .ge (.cast .u64 x) (.literal .int k)) ((intWord b).toNat ≥ k) := by
  unfold Test
  rw [eval_binary .ge (eval_cast hx .u64) (eval_literal (int_literal h))]
  change some (truth (CType.u64.convert (CType.u64.convert b) ≥ CType.u64.convert k)) = _
  rw [convert_id (convert_range .u64 b), convert_id (u64_literal h), u64_convert]
  simp

private theorem eval_bound (h : InRange r n) :
    Eval get (.cast (.fixed r) (constant n)) (.fixed r) n :=
  eval_cast_eq (eval_constant (Int.le_trans (range_limits r).1 h.1)
    (Int.le_trans h.2 (range_limits r).2)) h

theorem eval_lower (hx : Eval get x (.fixed r) a) (ha : InRange r a) (h : InRange r bound) :
    Test get (.binary .lt x (.cast (.fixed r) (constant bound))) (a < bound) := by
  unfold Test
  rw [eval_binary .lt hx (eval_bound h)]
  simp [binary,common_self,convert_id (fits_promote ha),convert_id (fits_promote h)]

theorem eval_upper (hx : Eval get x (.fixed r) a) (ha : InRange r a) (h : InRange r bound) :
    Test get (.binary .gt x (.cast (.fixed r) (constant bound))) (bound < a) := by
  unfold Test
  rw [eval_binary .gt hx (eval_bound h)]
  simp [binary,common_self,convert_id (fits_promote ha),convert_id (fits_promote h)]

end ViveProofs.Renderer
