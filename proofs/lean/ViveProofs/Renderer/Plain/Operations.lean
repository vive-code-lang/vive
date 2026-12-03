-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Plain.Residues

/-! Value semantics of unguarded C integer expressions,
    including the final conversion at the assignment. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Arithmetic
open Vive.C.Scalar
open Native.ScalarC (count)

variable {get : Lookup} {r dst : IntRep} {t₁ t₂ : CType} {x y : Expr} {a b : Int}

/-- The assignment first computes the right hand side, then
    converts that value to the declared destination type. -/
def Stores (get : Lookup) (rhs : Expr) (target : CType) (n : Int) :=
  ∃ value, rhs.eval get = some value ∧ target.convert value.val = n

theorem Stores.convert (hx : Eval get x t₁ a) (ty : CType) : Stores get x ty (ty.convert a) :=
  ⟨_,hx,rfl⟩

theorem Stores.cast (h : Stores get x t₁ a) : Stores get (.cast t₁ x) t₁ a := by
  obtain ⟨⟨ty,v⟩,hv,rfl⟩ := h
  exact ⟨_,eval_cast hv _,convert_id (convert_range _ _)⟩

theorem copy (hx : Eval get x t₁ a) (d : IntRep) :
    Stores get (.cast (.fixed d) x) (.fixed d) (represent d a) :=
  (Stores.convert hx (.fixed d)).cast

private theorem u64mod (a : Int) : CType.u64.convert a = a % 2^64 := rfl

private theorem finish (h : Eval get x .u64 (CType.u64.convert a)) (d : IntRep) :
    Stores get (.cast (.fixed d) x) (.fixed d) (represent d a) := by
  simpa only [via_word] using (Stores.convert h (.fixed d)).cast

/-- Modular operations are evaluated in uint64_t and reduced to
    the destination width after the unsigned operation. -/
theorem wrapping (op : Binary) (f : Int → Int → Int)
    (rule : ∀ j k, binary op ⟨.u64,j⟩ ⟨.u64,k⟩ = some (converted .u64 (f (CType.u64.convert j) (CType.u64.convert k))))
    (law : ∀ j k m, f j k % m = f (j % m) (k % m) % m)
    (hx : Eval get x t₁ a) (hy : Eval get y t₂ b) (d : IntRep) :
    Stores get (.cast (.fixed d) (.binary op (.cast .u64 x) (.cast .u64 y))) (.fixed d) (represent d (f a b)) := by
  apply finish
  unfold Eval
  rw [eval_binary op (eval_cast hx .u64) (eval_cast hy .u64),rule,convert_id (convert_range .u64 a),convert_id (convert_range .u64 b)]
  simp only [converted,u64mod,←law]

theorem shift_left (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b) (d : IntRep) :
    Stores get (.cast (.fixed d) (.binary .shl (.cast .u64 x) (count (r.bits-1) y))) (.fixed d)
      (represent d (a * 2^(b % (r.bits : Int)).toNat)) := by
  let k := masked b (r.bits-1)
  obtain ⟨bound,small⟩ := count_valid r b
  have below : k < 64 := Nat.lt_of_lt_of_le small (bits_bound r).1
  have reduce_ : CType.u64.convert (CType.u64.convert a * 2^k) = CType.u64.convert (a * 2^k) := by
    simp only [u64mod]
    rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]
  rw [←mask_mod]
  apply finish
  unfold Eval
  rw [eval_binary .shl (eval_cast hx .u64) (eval_count hy bound)]
  change (if 0 ≤ (k : Int) ∧ (k : Int) < 64 then some (converted .u64 (CType.u64.convert a * 2^k)) else none) = _
  rw [if_pos (by omega)]
  exact congrArg (fun z => some (Number.mk .u64 z)) reduce_

theorem shift_right (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b) (d : IntRep) :
    Stores get (.binary .shr x (count (r.bits-1) y)) (.fixed d) (represent d (a / 2^(b % (r.bits : Int)).toNat)) := by
  obtain ⟨bound,small⟩ := count_valid r b
  have result := Stores.convert (eval_shr hx hy bound small) (.fixed d)
  simpa [representation,Int.shiftRight_eq_div_pow,Int.natCast_pow,mask_mod] using result

/-- Three promoted bitwise operators obey the same truncation law. -/
theorem logical (op : Binary) (f : Nat → Nat → Nat)
    (rule : ∀ (t : CType) j k, let u := t.common t
      binary op ⟨t,j⟩ ⟨t,k⟩ = some (converted u (f (u.pattern (u.convert j)) (u.pattern (u.convert k)))))
    (law : ∀ j k m, f j k % 2^m = f (j%2^m) (k%2^m))
    (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b) (ha : InRange r a) (hb : InRange r b) :
    Stores get (.binary op x y) (.fixed r) (represent r (f (pattern r a) (pattern r b))) := by
  let t := (CType.fixed r).promote
  refine ⟨converted t (f (t.pattern a) (t.pattern b)),?_,bitwise r a b f law⟩
  rw [eval_binary op hx hy,rule,common_self,convert_id (fits_promote ha),convert_id (fits_promote hb)]

theorem fits_one (t : CType) : t.Fits 1 := by
  cases t
  case fixed r => obtain ⟨s,w⟩ := r; cases s <;> cases w <;> decide
  all_goals decide

theorem compare (op : Binary) (test : Int → Int → Bool)
    (rule : ∀ (t : CType) j k, let u := t.common t
      binary op ⟨t,j⟩ ⟨t,k⟩ = some (truth (test (u.convert j) (u.convert k))))
    (hx : Eval get x (.fixed r) a) (hy : Eval get y (.fixed r) b) (ha : InRange r a) (hb : InRange r b) (dst : CType) :
    Stores get (.binary op x y) dst (if test a b then 1 else 0) := by
  refine ⟨truth (test a b),?_,?_⟩
  · rw [eval_binary op hx hy,rule,common_self,convert_id (fits_promote ha),convert_id (fits_promote hb)]
  exact convert_id (by unfold truth; split <;> first | exact fits_one dst | exact fits_zero dst)

end ViveProofs.Renderer.Plain
