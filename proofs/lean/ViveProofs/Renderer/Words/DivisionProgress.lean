-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Progress
import ViveProofs.Renderer.Words.Division

/-! Definite initialization after the quotient and remainder step. -/
namespace ViveProofs.Renderer.Words.Division
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {graph : Checked} {root : String} {notes : Typing.Notes} {quot rem pc yes no : Nat}
variable {x y : Arg} {held : Typing.Frame} {g : Typing.Env}

private theorem writes (h : Supplied held slots) :
    Supplied ((held.setIfInBounds rem s).setIfInBounds quot t) (values slots quot rem a b) := by
  intro i need range
  have inside : i < slots.size := by simpa [values] using range
  by_cases second : rem = i
  · subst rem
    exact ⟨.word (a%b),by simp [values,Array.set!_eq_setIfInBounds,inside]⟩
  by_cases first : quot = i
  · subst quot
    exact ⟨.word (a/b),by simp [values,Array.set!_eq_setIfInBounds,inside,Array.getElem?_setIfInBounds_ne second]⟩
  have old : Typing.Holds held i true := by
    simpa [Typing.Holds,Array.getElem?_setIfInBounds_ne first,Array.getElem?_setIfInBounds_ne second] using need
  simpa [Present,values,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne first,Array.getElem?_setIfInBounds_ne second]
    using h i old inside

private theorem supplied (h : Supplied held slots) :
    Supplied (Typing.result g (Typing.retire g held (.divmod quot rem x y)) (.divmod quot rem x y) true)
      (values slots quot rem a b) := by
  cases x <;> cases y <;> exact writes h

private theorem refusal (read : readArg slots y = .ok 0) :
    Typing.refuses g pc s (.divmod quot rem x y) := by
  obtain ⟨_,vacancy⟩ := s
  cases y with
  | reg _ => cases vacancy <;> rfl
  | lit _ => cases read; cases vacancy <;> rfl

theorem progress (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (live : Aligned w addr store slots) (site : q.code[pc]? = some (.step (.divmod quot rem x y) yes no))
    (rule : ScalarC.Workers.Division.Valid w pcs quot rem x y yes no) :
    Progress graph root notes policy q pc slots m := by
  have reads := ready.reads typed site
  have both : Uses (point notes q pc).frame x y := by cases x <;> cases y <;> exact reads.1
  obtain ⟨a,b,l,r⟩ := pair_reads rule.1 rule.2.1 both ready.supplied live
  refine ⟨_,advance_div site l r,?_⟩
  split
  · subst b
    exact ready.next typed site (.refusal (refusal r)) ready.supplied
  · exact ready.next typed site .success (supplied ready.supplied)

end ViveProofs.Renderer.Words.Division
