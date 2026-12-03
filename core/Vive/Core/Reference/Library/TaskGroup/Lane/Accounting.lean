-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Loop

/-! Count the jobs run by a lane, locate the remaining prefix and
    account for cells outside the claimed suffix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Claim (Request)
open Destination (Cell)
variable {r t : Request} {act : Callback}

theorem Answer.published (h : Answer act r ok v m) :
    (advance r ok v m).arena = r.arena.setIfInBounds r.index.toNat (.filled (outcome ok v)) := by
  have original := (Request.account h.claimed).2.2.1
  simp [Request.arena,advance,settle,h.arenas,original,Request.store,Destination.settle]

theorem Answer.filled (h : Answer act r ok v m) :
    (advance r ok v m).arena[r.index.toNat]? = some (.filled (outcome ok v)) := by
  have old := (Request.account h.claimed).2.2.2.1
  have inside := (Array.getElem?_eq_some_iff.mp old).1
  simp [h.published,inside]

theorem Answer.elsewhere (h : Answer act r ok v m) (diff : pool ≠ r.pool) :
    (advance r ok v m).memory.arenas[pool]? = r.memory.arenas[pool]? := by
  have original := (Request.account h.claimed).2.2.1
  simp [advance,settle,h.arenas,original,Request.store,Std.HashMap.getElem?_insert,Ne.symm diff]

theorem History.shape (h : History act r c xs t d) :
    t.capacity = r.capacity ∧ t.pool = r.pool ∧ t.policy = r.policy ∧ t.arena.size = r.arena.size := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | next job _ ih => rw [job.published,Array.size_setIfInBounds] at ih; exact ih

theorem History.count (h : History act r c xs t d) : t.jobs.size + xs.length = r.jobs.size := by
  induction h with
  | nil => rfl
  | next job _ ih =>
    have less := job.smaller
    simp only [advance_size,List.length_cons] at *
    omega

theorem History.kept (h : History act r c xs t d) (kept : i < t.jobs.size) : t.jobs[i]? = r.jobs[i]? := by
  induction h with
  | nil => rfl
  | next job tail ih =>
    have size := tail.count
    rw [ih kept]
    have before : i < _ := Nat.lt_of_lt_of_le kept (Nat.le.intro size)
    simp only [advance_size] at before
    simp only [advance,Array.getElem?_pop,if_pos before]

theorem History.unstarted (h : History act r c xs t d) : t.jobs = r.jobs.extract 0 t.jobs.size := by
  have len := h.count
  have short : min t.jobs.size r.jobs.size = t.jobs.size := Nat.min_eq_left (by omega)
  apply Array.ext_getElem?
  intro i
  by_cases kept : i < t.jobs.size
  · simpa only [Array.getElem?_extract,short,Nat.sub_zero,Nat.zero_add,if_pos kept] using h.kept kept
  · simp [Array.getElem?_extract,short,kept,Array.getElem?_eq_none (show t.jobs.size ≤ i by omega)]

theorem History.other (h : History act r c xs t d) (diff : pool ≠ r.pool) :
    t.memory.arenas[pool]? = r.memory.arenas[pool]? := by
  induction h with
  | nil => rfl
  | next job _ ih => exact (ih diff).trans (job.elsewhere diff)

def Outside (r t : Request) (i : Nat) := i < t.jobs.size ∨ r.jobs.size ≤ i

theorem History.untouched (h : History act r c xs t d) (away : Outside r t i) : t.arena[i]? = r.arena[i]? := by
  induction h with
  | nil => rfl
  | @next r ok v m xs t flag job tail ih =>
    have index := (Request.account job.claimed).1
    have len := tail.count
    simp only [advance_size] at len
    unfold Outside at away
    have ne : r.index.toNat ≠ i := by omega
    rw [ih (by unfold Outside; simp only [advance_size]; omega),job.published,Array.getElem?_setIfInBounds_ne ne]

end Vive.Core.Reference.Library.TaskGroup.Lane
