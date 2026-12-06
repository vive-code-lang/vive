-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Algebra

/-! Every argument to a word selection helper is evaluated before
    entering its body. The inferred minimum and maximum agree on ties. -/
namespace ViveProofs.Renderer.Words
open Vive.Core Native Reference
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (selection)
variable {get : Lookup} {l r yes no : Expr} {a b u v : UInt64}
variable {slots : Slots} {op : Cmp} {x y t n : Arg}

theorem choose_eval (test : Test get condition take) (left : Eval get yes ty u.toNat) (right : Eval get no tz v.toNat) :
    WordVal get (.wordSelect condition yes no) (if take then u else v) := by
  unfold WordVal
  unfold Eval at left right ⊢
  unfold Test at test
  rw [Expr.eval,test,left,right]
  cases take <;> simp [Helpers.specified,truth,selectWord,converted,word_cast]

theorem extreme_eval (greater : Bool) (order : op ≠ .eq)
    (left : WordVal get l a) (right : WordVal get r b) :
    WordVal get (.wordExtreme greater l r) (if op.eval a b then (if greater then b else a) else (if greater then a else b)) := by
  unfold WordVal Eval at left right ⊢
  rw [Expr.eval,left,right]
  cases op <;> try contradiction
  all_goals cases greater <;>
    simp [Helpers.specified,extremeWord,word_cast,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> split <;> omega

private theorem recognized (ok : StoredWord.selectsMin op x y t n) : op ≠ .eq ∧ t = x ∧ n = y := by
  cases op <;> simp [StoredWord.selectsMin] at ok ⊢ <;> exact ok

theorem selection_eval (lread : readArg slots x = .ok a) (rread : readArg slots y = .ok b)
    (yesRead : readArg slots t = .ok u) (noRead : readArg slots n = .ok v)
    (lhs : WordVal get l a) (rhs : WordVal get r b) (left : WordVal get yes u) (right : WordVal get no v) :
    WordVal get (selection op x y t n l r yes no) (if op.eval a b then u else v) := by
  unfold selection
  split
  · rename_i h
    obtain ⟨order,rfl,rfl⟩ := recognized h
    cases Except.ok.inj (lread.symm.trans yesRead)
    cases Except.ok.inj (rread.symm.trans noRead)
    exact extreme_eval false order lhs rhs
  split
  · rename_i h
    obtain ⟨order,rfl,rfl⟩ := recognized h
    cases Except.ok.inj (lread.symm.trans noRead)
    cases Except.ok.inj (rread.symm.trans yesRead)
    exact extreme_eval true order lhs rhs
  exact choose_eval (cmp op lhs rhs) left right

end ViveProofs.Renderer.Words
