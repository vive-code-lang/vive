-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Frame
import Vive.Core.Reference.Library.Collection.Delegate

/-! The lower size hint rounds the unread byte count up in
    groups of three. Both limits account for a held surrogate. -/
namespace Vive.Core.Reference.Library.UTF16

open Collection (Input Scalar value evaluate index bits yes)
open UTF8.Characters.Plan (front limit owner)
open Adapter (Diagram)
namespace Hint
def width := UTF8.Characters.Plan.limit-front
def q := Collection.compute .quotient width 3
def rem := Collection.compute .remainder width 3
def values (n x : Scalar) := yes [bits (n+x),bits (width+x)]
def result (x : Scalar) := Diagram.branch (Collection.Question.cmp .eq rem 0) (values q x) (values (q+1) x)
def args := [owner,Plan.token front Plan.hold]
def plan := Collection.readOnly args 2 (.branch (.cmp .eq Plan.hold 0) (result 0) (result 1))
def out (s : Cursor) := [Value.word s.low.toUInt64,Value.word s.high.toUInt64]
def spec (s : Cursor) := Collection.Laws.observed s.env args 2 (some (out s))

variable (s : Cursor)
private theorem count : index s.env width=s.width := by
  unfold width; rw [Collection.Laws.sub _ (by rw [Cursor.left,Cursor.right]; exact s.chars.lowBound),Cursor.left,Cursor.right]; rfl
private theorem quotient : index s.env q=s.width/3 := by
  change (evaluate s.env width / 3).toNat=_
  rw [UInt64.toNat_div,←count]; rfl
private theorem residue : index s.env rem=s.width%3 := by
  change (evaluate s.env width % 3).toNat=_
  rw [UInt64.toNat_mod,←count]; rfl
def ceil := (s.width+2)/3
theorem ceil_eq : index s.env (if index s.env rem=0 then q else q+1)=ceil s := by
  have max := s.size
  unfold Cursor.high at max
  unfold ceil
  split
  · rename_i eq
    rw [residue] at eq
    rw [quotient]; omega
  · rename_i ne
    rw [residue] at ne
    rw [Collection.Laws.add _ (by rw [quotient,Collection.Laws.atOne]; omega),quotient,Collection.Laws.atOne]; omega
private theorem accept (a b : Scalar) (lo : index s.env a=ceil s) (extra : index s.env b=s.extra) :
    ((values a b).eval (Collection.Question.test s.env)).map (List.map (value s.env))=some (out s) := by
  have u : index s.env (width+b)=s.high := by
    rw [Collection.Laws.add _ (by rw [count,extra]; exact s.size),count,extra]; rfl
  have t : index s.env (a+b)=s.low := by
    have bound := Nat.lt_of_le_of_lt (Nat.le_trans s.bounds.1 s.bounds.2) s.size
    rw [Collection.Laws.add _ (by rw [lo,extra]; exact bound),lo,extra]; rfl
  simp [values,yes,Diagram.eval,out,UTF8.Characters.Frame.word _ t,UTF8.Characters.Frame.word _ u]
private theorem both (b : Scalar) (extra : index s.env b=s.extra) :
    ((result b).eval (Collection.Question.test s.env)).map (List.map (value s.env))=some (out s) := by
  have n := ceil_eq s
  simp only [result,Diagram.eval,Collection.Laws.eq,Collection.Laws.atZero,decide_eq_true_eq]
  split at n <;> simp_all only [↓reduceIte] <;> exact accept s _ _ n extra
theorem exact_ : plan.spec s.env=spec s := by
  unfold plan; rw [Collection.Laws.read]; unfold spec
  simp only [Diagram.eval,Collection.Laws.eq,s.held_,Collection.Laws.atZero,decide_eq_true_eq]
  split <;> rw [both _ _ (by simp_all [Cursor.extra])]
def read? := Collection.Delegate.lift (c:=plan) spec Cursor.env exact_
end Hint

end Vive.Core.Reference.Library.UTF16
