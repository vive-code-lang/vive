-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Expressions
import ViveProofs.Compiler.Division
import ViveProofs.Compiler.Shift

/-! Definedness and results of the promoted C arithmetic expressions. -/

namespace ViveProofs.Renderer
open Vive.Core Arithmetic
open Vive.C.Scalar
open Native.ScalarC (count minusOne)
variable {get : Lookup} {r : IntRep} {x y : Expr} {mask : Nat} {a b : Int}

def masked (b : Int) (m : Nat) : Nat := (intWord b).toNat &&& m

theorem masked_lt (h : mask < 64) : masked b mask < 64 := Nat.lt_of_le_of_lt Nat.and_le_right h

private theorem pattern_u64 (n : Int) : CType.u64.pattern (CType.u64.convert n) = (intWord n).toNat := by
  change ((n % 2^64) % 2^64).toNat = _
  rw [Int.emod_emod,encode_nat]

private theorem word_count (h : mask < 64) : (intWord b &&& mask.toUInt64).toNat = masked b mask := by
  rw [UInt64.toNat_and]
  change _ &&& (UInt64.ofNat mask).toNat = _ &&& mask
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show mask < 2^64 by omega)]

theorem eval_count (hy : Eval get y t b) (h : mask < 64) :
    Eval get (count mask y) .u64 (masked b mask) := by
  have lit := eval_literal (get := get) (int_literal (Nat.le_of_lt h))
  have enc : (intWord mask).toNat = mask := by rw [encode_nat]; omega
  unfold Eval count
  rw [eval_binary .band (eval_cast hy .u64) lit]
  change some (converted .u64 (CType.u64.pattern (CType.u64.convert (CType.u64.convert b)) &&&
    CType.u64.pattern (CType.u64.convert mask) : Nat)) = _
  rw [convert_id (convert_range .u64 b), pattern_u64, pattern_u64, enc]
  change some (converted .u64 (masked b mask)) = _
  rw [converted, convert_id (u64_literal (Nat.le_of_lt (masked_lt h)))]

private theorem power_fits (k : Nat) (small : k < 64) : CType.u64.Fits (2^k) := by
  have lt : (2 : Nat) ^ k < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) small
  have eq : (↑((2:Nat)^k) : Int) = 2 ^ k := Int.natCast_pow 2 k
  change 0 ≤ (2 : Int)^k ∧ (2 : Int)^k ≤ 2^64 - 1
  rw [← eq]
  exact ⟨Int.ofNat_nonneg _, Int.le_sub_one_of_lt (Int.ofNat_lt.mpr lt)⟩

theorem eval_scale (hy : Eval get y t b) (h : mask < 64) :
    Eval get (.binary .shl (.literal .u64 1) (count mask y)) .u64 (2 ^ masked b mask) := by
  have one : Eval get (.literal .u64 1) .u64 1 := rfl
  have small := masked_lt (b := b) h
  unfold Eval
  rw [eval_binary .shl one (eval_count hy h)]
  change (if (0 : Int) ≤ masked b mask ∧ (masked b mask : Int) < 64 then
    arithmetic .u64 (1 * 2 ^ masked b mask) else none) = _
  rw [if_pos (by omega), Int.one_mul, arithmetic_fit (power_fits _ small)]

theorem plan_scale (h : mask < 64) :
    Compiler.operand (.scale mask) a b = some (2 ^ masked b mask) := by
  have small := masked_lt (b := b) h
  have fit : (2 : Nat) ^ masked b mask < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) small
  simp only [Compiler.operand, word_count h, small, ↓reduceIte, UInt64.toNat_shiftLeft, UInt64.reduceToNat,
    Nat.mod_eq_of_lt small, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit, Int.natCast_pow]
  rfl

theorem eval_shr (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b)
    (h : mask < 64) (k : masked b mask < r.bits) :
    Eval get (.binary .shr x (count mask y)) (CType.fixed r).promote (a >>> masked b mask) := by
  have wide := (bits_bound r).2
  unfold Eval
  rw [eval_binary .shr hx (eval_count hy h)]
  change (if (0 : Int) ≤ masked b mask ∧ (masked b mask : Int) < (CType.fixed r).promote.bits then
    some (Number.mk (CType.fixed r).promote (a >>> masked b mask)) else none) = _
  rw [if_pos (by omega)]

theorem eval_div (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b)
    (ha : InRange r a) (hb : InRange r b) (nz : b ≠ 0) (ok : InRange r (a.tdiv b)) :
    Eval get (.binary .div x y) (CType.fixed r).promote (a.tdiv b) := by
  unfold Eval
  rw [eval_binary .div hx hy]
  simp [binary, common_self, convert_id (fits_promote ha), convert_id (fits_promote hb),
    nz, fits_promote ok]

theorem eval_rem (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b)
    (ha : InRange r a) (hb : InRange r b) (nz : b ≠ 0) (ok : InRange r (a.tdiv b)) :
    Eval get (.binary .rem x y) (CType.fixed r).promote (a.tmod b) := by
  unfold Eval
  rw [eval_binary .rem hx hy]
  simp [binary, common_self, convert_id (fits_promote ha), convert_id (fits_promote hb),
    nz, fits_promote ok]

abbrev TypeOf (get : Lookup) (x : Expr) (t : CType) := x.type get = some t

/-- The conditional operand bypasses the remainder expression when the
    divisor is minus one. This includes the unrepresentable quotient. -/
theorem eval_signed_rem (s : r.signed) (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b)
    (tx : TypeOf get x (.fixed r)) (ty : TypeOf get y (.fixed r))
    (ha : InRange r a) (hb : InRange r b) (nz : b ≠ 0) :
    Eval get (.cond (.binary .eq y minusOne) (.literal .int 0) (.binary .rem x y))
      (CType.fixed r).promote (a.tmod b) := by
  have test := eval_is_neg_one s hy hb
  have remTy : (Expr.binary .rem x y).type get = some (CType.fixed r).promote := by
    unfold TypeOf at tx ty
    simp [Expr.type,tx,ty,Binary.type,common_self]
  have litTy : (Expr.literal .int 0).type get = some .int := rfl
  have fit := fits_promote (Compiler.remainder_fits r ha hb nz)
  unfold Eval
  unfold Test at test
  rw [Expr.eval, litTy, remTy, test]
  by_cases h : b = -1
  · have zero : a.tmod b = 0 := by rw [h,Int.tmod_neg,Int.tmod_one]
    rw [zero]
    have val : (Expr.literal .int 0).eval get = some ⟨.int,0⟩ := eval_zero
    simp [h, truth, val, common_cond, converted, convert_id (fits_zero _)]
  · have div := (Compiler.quotient_fits r ha hb nz).mpr (fun fail => h fail.2.2)
    have val := eval_rem hx hy ha hb nz div
    unfold Eval at val
    simp [h, truth, val, common_cond, converted, convert_id fit]

end ViveProofs.Renderer
