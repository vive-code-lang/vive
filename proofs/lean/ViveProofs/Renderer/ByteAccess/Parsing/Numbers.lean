-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Expressions
import ViveProofs.Renderer.ByteAccess.Parsing.Guards

/-! Scalar C comparisons of nonnegative, representable words use
    their mathematical order after the usual conversions. -/
namespace ViveProofs.Renderer.ByteAccess.Parsing
open Vive.C
open Scalar (Expr Place Tokens)
open Views.Transfer

open Scalar (CType Lookup truth)

/-- A nonnegative mathematical word in any representable C type. -/
def Word (get : Lookup) (expr : Expr) (value : UInt64) :=
  ∃ ty, Eval get expr ty value.toNat ∧ (value.toNat : Int) ≤ ty.upper

variable {get : Lookup}

private theorem range (ty other : CType) :
    ty.upper ≤ (ty.common other).upper ∧ other.upper ≤ (ty.common other).upper := by
  rcases ty with ⟨⟨_|_,_|_|_|_⟩⟩|_ <;>
  rcases other with ⟨⟨_|_,_|_|_|_⟩⟩|_ <;> decide

private theorem conversion (n : Nat) (hi : (n : Int) ≤ ty.upper) : (ty : CType).convert n = n := by
  apply convert_id
  have := (fits_zero ty).1
  exact ⟨by omega,hi⟩

private theorem preserved (x : Word get a v) (y : Word get b w) :
    ∃ ta tb, Eval get a ta v.toNat ∧ Eval get b tb w.toNat ∧
      (ta.common tb).convert v.toNat = v.toNat ∧ (ta.common tb).convert w.toNat = w.toNat := by
  obtain ⟨ta,av,ar⟩ := x
  obtain ⟨tb,bv,br⟩ := y
  have both := range ta tb
  exact ⟨ta,tb,av,bv,conversion _ (Int.le_trans ar both.1),conversion _ (Int.le_trans br both.2)⟩

theorem Word.equal (x : Word get a v) (y : Word get b w) : Renderer.Test get (.binary .eq a b) (v == w) := by
  obtain ⟨ta,tb,av,bv,ar,br⟩ := preserved x y
  unfold Renderer.Test
  rw [eval_binary .eq av bv]
  by_cases same : v = w
  · subst w; simp [Scalar.binary,ar,br]
  · have diff : (v.toNat : Int) ≠ w.toNat := by
      intro e
      apply same
      apply UInt64.toNat_inj.mp
      omega
    simp [Scalar.binary,ar,br,beq_eq_false_iff_ne.mpr same,beq_eq_false_iff_ne.mpr diff]

theorem Word.lt (x : Word get a v) (y : Word get b w) : Renderer.Test get (.binary .lt a b) (v < w) := by
  obtain ⟨ta,tb,av,bv,ar,br⟩ := preserved x y
  unfold Renderer.Test
  rw [eval_binary .lt av bv]
  simp [Scalar.binary,ar,br,UInt64.lt_iff_toNat_lt]

theorem Word.le (x : Word get a v) (y : Word get b w) : Renderer.Test get (.binary .le a b) (v ≤ w) := by
  obtain ⟨ta,tb,av,bv,ar,br⟩ := preserved x y
  unfold Renderer.Test
  rw [eval_binary .le av bv]
  simp [Scalar.binary,ar,br,UInt64.le_iff_toNat_le]

private theorem max : Word get (.literal .int 255) 255 := ⟨.int,rfl,by decide⟩

theorem Word.bound (x : Word get a v) : Renderer.Test get (small a) (v ≤ 255) := Word.le x max

theorem Word.narrow (x : Word get a v) :
    Eval get (.cast (.fixed ⟨false,.u8⟩) a) (.fixed ⟨false,.u8⟩) v.toUInt8.toNat := by
  obtain ⟨ty,av,_⟩ := x
  have eq : (CType.fixed ⟨false,.u8⟩).convert v.toNat = v.toUInt8.toNat := by
    rw [UInt64.toNat_toUInt8]
    change (v.toNat : Int) % 256 = ↑(v.toNat % 256)
    omega
  simpa only [eq] using eval_cast av (.fixed ⟨false,.u8⟩)

/-- A preflight flag uses C truth, allowing every nonzero scalar. -/
def Flag (get : Lookup) (expr : Expr) (value : Bool) :=
  ∃ v, expr.eval get = some v ∧ (v.val != 0) = value

theorem Flag.or (x : Flag get flag b) (y : Renderer.Test get test c) :
    Renderer.Test get (.orElse flag test) (b || c) := by
  obtain ⟨v,h,truth_⟩ := x
  unfold Renderer.Test at *
  rw [Expr.eval,h,y]
  cases b <;> cases c <;> simp_all [truth]

end ViveProofs.Renderer.ByteAccess.Parsing
