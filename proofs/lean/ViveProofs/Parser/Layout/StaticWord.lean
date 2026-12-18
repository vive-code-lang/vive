-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.CodeScope
import ViveProofs.Parser.Expression
import ViveProofs.Grammar.Lexer.Parentheses

namespace ViveProofs.Parser.Layout.CodeScope
open Vive
open Surface
open Frame.Logical.CodeScope

/-- After resolving code references, only literals and arithmetic contribute digits.
    Neither a procedure nor a runtime place can supply a value. -/
inductive Constant : Expr → Int → Prop
  | literal : Constant (.literal t n) n
  | typed {n : Nat} (name : Frame.StaticWord.integer? op.text = some rep) (fit : (Vive.Core.IntDomain.full rep).contains n) :
      Constant (.call op ⟨[.literal t n]⟩) n
  | binary (op : t.text ∈ ["+", "-", "*", "/", "%"]) (left : Constant a x)
      (right : Constant b y) (result : IntegerConstant.evaluate "" t x y false = .ok z) :
      Constant (.binary t a b) z

open Frame.Dimension (fold)

private theorem joined : fold (.binary op a b) = fold.applyOp op (fold a) (fold b) :=
  Infix.expression fold (fun t _ _ => fold.applyOp t) (fun _ _ _ => by rw [fold]) op a b

private theorem supported (s : String) :
    (IntegerOp.parse? s).any (fun f => f matches .add | .sub | .mul | .div | .rem) = true ↔
      s ∈ ["+", "-", "*", "/", "%"] := by
  unfold IntegerOp.parse?
  split <;> try simp_all
  unfold IntegerOp.shift?
  split <;> simp_all

private theorem sound (hit : fold e = some w) : Constant e w := by
  cases e
  case literal t n =>
    rw [fold] at hit
    cases Option.some.inj hit
    exact .literal
  case call op args =>
    rw [fold.eq_def] at hit
    split at hit <;> try contradiction
    rename_i eq
    simp [guard,bind,Option.bind_eq_some] at hit
    obtain ⟨rep,name,fit,rfl⟩ := hit
    rw [eq]
    exact .typed name fit
  case binary op x y =>
    rw [joined] at hit
    simp [fold.applyOp,guard,bind,Option.bind_eq_some] at hit
    obtain ⟨kind,l,h,r,k,ok⟩ := hit
    change (IntegerConstant.evaluate "" op l r false).toOption = some w at ok
    cases value : IntegerConstant.evaluate "" op l r false <;> simp [value,Except.toOption] at ok
    subst w
    exact .binary ((supported _).mp kind) (sound h) (sound k) value
  all_goals simp [fold] at hit
termination_by sizeOf e

theorem computed_iff : fold e = some w ↔ Constant e w := by
  refine ⟨sound,?_⟩
  intro c
  induction c with
  | literal => rw [fold]
  | typed name fit => simp [fold,name,fit,guard,bind]
  | binary op _ _ result left right =>
    rw [joined,left,right]
    unfold IntegerConstant.evaluate at result
    simp [fold.applyOp,guard,bind,Option.bind_eq_some,result,Except.toOption]
    exact (supported _).mpr op

theorem opener_iff : Formula.opener ts i ↔ i+1 < ts.size ∧
    ts[i]!.text = "{" ∧ ts[i+1]!.text = "(" ∧ Frame.Template.adjacent ts i := by
  unfold Formula.opener
  split
  · rename_i h
    have a := Grammar.Lexer.Parentheses.singleByte_eq ts[i].text (c:='{') (by decide) (by decide)
    have b := Grammar.Lexer.Parentheses.singleByte_eq ts[i+1].text (c:='(') (by decide) (by decide)
    rw [getElem!_pos ts i (by omega),getElem!_pos ts (i+1) h]
    simp only [Bool.and_eq_true,beq_iff_eq,a,b,h,true_and,and_assoc]
  · rename_i h
    simp [h]

end ViveProofs.Parser.Layout.CodeScope
