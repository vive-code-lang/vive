-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Finish
import ViveProofs.Libraries.Resident.Sort.Direction
import ViveProofs.Libraries.Resident.Sort.Mirror
import ViveProofs.Libraries.Resident.Sort.Candidate

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

private def start (w : Window) (xs : Storage) (s : Bank) :=
  ((prepared w xs s).set 5 none).set 7 none

variable {w : Window} (g : Layout p q) (a : g.engine.Accepts w) (ready : w.Valid xs)

include a ready in
private theorem sample (s : Bank) :
    PC g pol 9 m ((prepared w xs s).set 7 none) (result w xs m) := by
  obtain ⟨_,_,_,_,ran,decision,rfl,rfl,rfl,tag⟩ := Candidate.run g a ready
  refine At.call g.candidate (g.body.site 9) (·.set 7 (decision.map Value.word)) ran rfl (by exact Nat.le_refl 6)
    (restore_set (by simp) rfl) ?_
  cases decision with
  | none => exact refused g rfl ready .same tag
  | some flag =>
    refine At.zero (g.body.site 10) flag rfl ?_ ?_
    · intro _
      exact At.rebase (Finish.run g a ready) rfl
    · intro _
      refine Mirror.step (g.body.site 11) ready rfl rfl rfl ?_
      intro ys valid reflected
      refine before ?_ (Mirror.edits reflected)
      exact At.rebase (Finish.run g a valid) rfl

include a ready in
private theorem direction (s : Bank) : PC g pol 2 m (start w xs s) (result w xs m) := by
  refine openSlice (g.body.site 2) ready rfl rfl rfl ?_
  obtain ⟨_,_,_,_,ran,way,rfl,rfl,rfl,trend⟩ := Direction.run g a ready
  refine At.call g.direction (g.body.site 3) (·.set 5 (way.bind (word ∘ IndexedSort.Direction.code)))
    ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
  cases way with
  | none =>
    refine dropSlice (g.body.site 23) w xs rfl ?_
    exact refused g rfl ready .same trend
  | some way =>
    refine dropSlice (g.body.site 4) w xs rfl ?_
    cases way with
    | ascending =>
      refine At.test (g.body.site 5) true rfl ?_
      exact returned (g.body.site 22) rfl ready .same trend
    | descending =>
      refine At.test (g.body.site 5) false rfl ?_
      refine At.test (g.body.site 6) true rfl ?_
      refine Mirror.step (g.body.site 7) ready rfl rfl rfl ?_
      intro ys live swapped
      have ordered : Sorted w.order (w.read ys) w.n := by rw [swapped]; exact Mirror.sorted trend
      exact returned (g.body.site 8) rfl live (Mirror.edits swapped) ordered
    | mixed =>
      refine At.test (g.body.site 5) false rfl ?_
      refine At.test (g.body.site 6) false rfl ?_
      exact At.rebase (sample g a ready) rfl

include a ready in
/-- In-place sorting by the supplied comparator. A refusal can follow
    completed exchanges, but each resident remains within the window. -/
theorem byOrder :
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (w.childArgs xs)) m ok (w.childArgs ys) m ∧
      Result w xs ys 0 w.n ok := by
  have h : Produces p pol (Machine.frame q (w.childArgs xs)) m (result w xs m) := by
    refine Produces.start g.body (n := 13) (s := w.child xs Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 12 1 rfl ?_
    refine At.write (g.body.site 1) 8 w.n.toUInt64 rfl ?_
    exact At.rebase (direction g a ready) rfl
  obtain ⟨fuel,ok,_,_,ran,ys,rfl,rfl,done⟩ := h
  exact ⟨fuel,ok,ys,ran,done⟩

end Unstable

end ViveProofs.Libraries.Resident
