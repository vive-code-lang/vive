-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.StaticWord
import ViveProofs.Parser.Infix
import ViveProofs.Parser.Layout.Rendering

/-! A selected operand must be a word. Boolean operators may omit the
    right operand. Ordinary binary arithmetic uses the unsigned rules. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (checked eval)

def Fits (n : Int) := 0 ≤ n ∧ n < UInt64.size

private theorem checked_iff : checked path site n = .ok v ↔ Fits n ∧ n = v := by
  simp only [checked,Fits,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all only [Except.ok.injEq,failAt,reduceCtorEq,true_and,false_and]

def Evaluates (path : String) : Expr → Int → Prop
  | .literal _ n,v => Fits n ∧ (n:Int) = v
  | .boolean _ b,v => (if b then 1 else 0) = v
  | .unary op e,v => ∃ x, Evaluates path e x ∧
      if op.text = "!" then (if x = 0 then 1 else 0) = v
      else op.text = "-" ∧ Fits (-x) ∧ -x = v
  | .binary op lhs rhs,v => ∃ x, Evaluates path lhs x ∧
      if op.text = "&&" ∧ x = 0 then 0 = v
      else if op.text = "||" ∧ x ≠ 0 then 1 = v
      else ∃ y, Evaluates path rhs y ∧ IntegerConstant.evaluate path op x y false = .ok v ∧ Fits v
  | _,_ => False
termination_by e _ => sizeOf e

theorem eval_iff : eval path e = .ok v ↔ Evaluates path e v := by
  induction e using Frame.StaticWord.eval.induct generalizing v with
  | case1 => rw [eval,Evaluates]; exact checked_iff
  | case2 => simp only [eval,Evaluates,pure,Except.pure,Except.ok.injEq]
  | case3 op e ih =>
    rw [eval,Evaluates,bind_result]
    refine exists_congr fun x => and_congr ih ?_
    by_cases neg : op.text = "!"
    · simp only [beq_iff_eq,neg,↓reduceIte,pure,Except.pure,Except.ok.injEq]
    · by_cases minus : op.text = "-" <;> simp [neg,minus,checked_iff,failAt]
  | case4 op a b left right =>
    rw [eval,Evaluates,bind_result]
    refine exists_congr fun x => and_congr left ?_
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    simp only [pure_bind]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    rw [bind_result]
    refine exists_congr fun y => and_congr right ?_
    cases IntegerConstant.evaluate path op x y false <;>
      simp only [checked_iff,failAt,reduceCtorEq,Except.ok.injEq,false_and]
    constructor <;> rintro ⟨a,b⟩ <;> subst v <;> simp_all
  | case5 e a b c d => rw [Frame.StaticWord.eval.eq_5 _ _ a b c d,Evaluates.eq_5 _ _ _ a b c d]; simp [failAt]

theorem Evaluates.fits (h : Evaluates path e v) : Fits v := by
  have zero : Fits 0 := by unfold Fits; decide
  have one : Fits 1 := by unfold Fits; decide
  unfold Evaluates at h
  split at h
  · exact h.2 ▸ h.1
  · rw [←h]; split <;> assumption
  · obtain ⟨_,_,h⟩ := h
    split at h
    · rw [←h]; split <;> assumption
    · exact h.2.2 ▸ h.2.1
  · obtain ⟨_,_,h⟩ := h
    split at h
    · exact h ▸ zero
    split at h
    · exact h ▸ one
    exact h.choose_spec.2.2
  · contradiction

end ViveProofs.Parser.Layout.Static
