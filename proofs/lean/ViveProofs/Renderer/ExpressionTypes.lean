-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Expressions

/-! A defined scalar expression produces a number of its static C
    type, including the promoted operands of a comparison or shift
    and both branches of the usual arithmetic conversions. -/
namespace ViveProofs.Renderer
open Vive.C.Scalar
variable {get : Lookup} {x : Expr} {v : Number}

private theorem unary_type (eq : unary op n = some v) :
    (if op = .logicalNot then CType.int else n.ty.promote) = v.ty := by
  cases op <;> simp only [unary,arithmetic] at eq
  case negate => split at eq <;> cases eq; rfl
  all_goals cases eq; rfl

private theorem binary_type (eq : binary op l r = some v) : op.type l.ty r.ty = v.ty := by
  cases op <;> simp only [binary,shift,arithmetic,Bool.false_eq_true,↓reduceIte] at eq
  all_goals repeat (first | (cases eq <;> rfl) | split at eq)

private theorem elem_type (eq : elementwise high l r = some v) : l.ty = v.ty := by
  unfold elementwise at eq
  split at eq <;> cases eq
  rfl

theorem eval_type (got : x.eval get = some v) : x.type get = some v.ty := by
  induction x generalizing v with
  | load src =>
    obtain ⟨c,read,rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest; cases done
    simp [Expr.type,read]
  | literal t i =>
    unfold Expr.eval at got
    split at got <;> cases got
    rfl
  | cast | unpredictable | wordCount =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp got; cases done
    rfl
  | compileTime => cases got; rfl
  | unary op _ ih =>
    obtain ⟨_,read,eq⟩ := Option.bind_eq_some.mp got
    have ty := unary_type eq
    cases op <;> simpa [Expr.type,ih read] using ty
  | binary op _ _ ix iy =>
    obtain ⟨_,l,done⟩ := Option.bind_eq_some.mp got
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some.mp done
    simp [Expr.type,ix l,iy r,binary_type eq]
  | cond =>
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_,two,rest⟩ := Option.bind_eq_some.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
    dsimp only at rest
    split at rest <;> obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest <;> cases done <;>
      simp [Expr.type,one,two,converted]
  | andAlso | orElse =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp got
    split at rest
    · cases rest; rfl
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
      cases done; rfl
  | elementwise _ _ _ ih _ =>
    obtain ⟨_,read,rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest
    rw [Expr.type,ih read,elem_type eq]
  | builtinCount =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp got
    simp only [Counter.intrinsic] at eq
    split at eq <;> cases eq
    rfl
  | wordSelect =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest; cases done
    rfl
  | wordExtreme | wordLanes =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest; cases done
    rfl
  | index =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp got
    dsimp only at rest
    split at rest
    · cases rest
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
      cases done; rfl

theorem choose_if (test : Eval get c tc flag) (left : Eval get x t n) (right : Eval get y u m) :
    Eval get (.cond c x y) (t.common u) ((t.common u).convert (if flag ≠ 0 then n else m)) := by
  unfold Eval
  rw [Expr.eval,eval_type left,eval_type right,test,left,right]
  by_cases h : flag = 0 <;> simp [h,converted]

protected theorem choose (test : Test get c b) (left : Eval get x t n) (right : Eval get y u m) :
    Eval get (.cond c x y) (t.common u) ((t.common u).convert (if b then n else m)) := by
  unfold Eval
  rw [Expr.eval,eval_type left,eval_type right,test,left,right]
  cases b <;> rfl

end ViveProofs.Renderer
