-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Plain
import ViveProofs.Renderer.Plain.Operations
import ViveProofs.Renderer.Checked

/-! All unguarded typed integer C expressions implement the
    mathematical instruction on converted operands. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Arithmetic
open Vive.C.Scalar
open Native.ScalarC.Plain (Compatible expression?)

variable {get : Lookup} {op : IntOp} {x y rhs : Expr} {a b : Int}

/-- After both source casts the expression and the converting
    assignment are defined and give the mathematical result. The
    comparisons may store their normalized result in any scalar type. -/
theorem evaluates (sel : expression? op x y = some rhs) (shape : Compatible op)
    (dest : op.fn.compares = false → t = .fixed op.dst.rep)
    (hx : Eval get (.cast (.fixed op.src) x) (.fixed op.src) a)
    (hy : Eval get (.cast (.fixed op.rightRep) y) (.fixed op.rightRep) b) :
    ∃ n, meaning op a b = some n ∧ Stores get rhs t n := by
  have ha := cast_range hx
  have hb := cast_range hy
  obtain ⟨fn,r,d⟩ := op
  cases fn <;> simp only [expression?,Option.some.injEq] at sel <;> first | subst rhs | contradiction
  all_goals simp only [meaning,Option.some.injEq,exists_eq_left']
  all_goals try rw [dest rfl]
  case set | bits => exact copy hx d.rep
  case wrapAdd => exact wrapping .add (· + ·) (by intro t x y; unfold Native.Integer.wrapRep; split <;> rfl) Int.add_emod hx hy d.rep
  case wrapSub => exact wrapping .sub (· - ·) (by intro t x y; unfold Native.Integer.wrapRep; split <;> rfl) Int.sub_emod hx hy d.rep
  case wrapMul => exact wrapping .mul (· * ·) (by intro t x y; unfold Native.Integer.wrapRep; split <;> rfl) Int.mul_emod hx hy d.rep
  case shl => exact shift_left hx hy d.rep
  case shr => exact shift_right hx hy d.rep
  case eq => simpa using compare .eq (· == ·) (fun _ _ _ => rfl) hx hy ha hb t
  case lt => simpa using compare .lt (fun a b => a < b) (fun _ _ _ => rfl) hx hy ha hb t
  case le => simpa using compare .le (fun a b => a ≤ b) (fun _ _ _ => rfl) hx hy ha hb t
  all_goals have same : r = d.rep := by simpa +decide [Compatible] using shape
  all_goals subst r
  case band => exact logical .band (· &&& ·) (fun _ _ _ => rfl) (@Nat.and_mod_two_pow) hx hy ha hb
  case bor => exact logical .bor (· ||| ·) (fun _ _ _ => rfl) (@Nat.or_mod_two_pow) hx hy ha hb
  case xor => exact logical .xor (· ^^^ ·) (fun _ _ _ => rfl) (@Nat.xor_mod_two_pow) hx hy ha hb

end ViveProofs.Renderer.Plain
