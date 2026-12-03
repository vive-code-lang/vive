-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Split

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Task Activation World)
open Scheduling (Side)

/-- A completed run at this address using a chronological sublist
    of the concrete schedule's stamps. -/
def Part (p : Checked) (path : List Side) (journal : List Stamp) (start : Task) (finish : Returned) :=
  ∃ log, log.Sublist journal ∧ Portion p path start log finish.task

theorem Portion.part {finish : Returned} (h : Portion p path t log finish.task) : Part p path log t finish :=
  ⟨log,.refl log,h⟩

theorem Part.finished (h : Part p path log (.returned stop grants banks) finish) :
    finish.task = .returned stop grants banks := by
  obtain ⟨_,_,piece⟩ := h
  exact piece.finished

theorem Part.frame (h : Part p path log (.active a) finish) :
    ∃ w t v, Active p a w t v ∧ (⟨path,.active a,t,w,v⟩ : Stamp) ∈ log ∧ Part p path log t finish := by
  obtain ⟨_,sub,run⟩ := h
  cases run with | cons step next =>
  cases step with | direct visit =>
  cases visit with | frame ok =>
  exact ⟨_,_,_,ok,sub.subset List.mem_cons_self,_,(List.sublist_cons_self ..).trans sub,next⟩

theorem Part.join (h : Part p path log (.joining a site c left right) done) :
    ∃ l r held bs w, Part p (path ++ [.left]) log left l ∧ Part p (path ++ [.right]) log right r ∧
      marker path a site c l r held bs w ∈ log ∧ Scheduler.rejoin c l.held r.held = .ok held ∧
      Part p path log (.active (Returned.resume a site l r held bs)) done := by
  obtain ⟨_,sub,run⟩ := h
  cases run.collect with
  | both l r weave first second ok rest =>
    have pre := (List.sublist_append_left _ _).trans sub
    have after := (List.sublist_append_right _ _).trans sub
    exact ⟨l,r,_,_,_,⟨_,weave.first.trans pre,first⟩,⟨_,weave.second.trans pre,second⟩,
      after.subset List.mem_cons_self,ok,_,(List.sublist_cons_self ..).trans after,rest⟩

end Vive.Compiler.Correspondence.Tasks.History
