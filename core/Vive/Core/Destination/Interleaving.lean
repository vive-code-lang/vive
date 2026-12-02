-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination.Certificate

namespace Vive.Core.Destination.Worker
open Reference

abbrev Workers := Nat → Option Cursor

def place (workers : Workers) (who : Nat) (value : Option Cursor) : Workers :=
  fun w => if w = who then value else workers w

def indices (workers : Workers) : Tickets := fun w => (workers w).bind Cursor.index

def Aligned (id : Nat) (workers : Workers) : Prop :=
  ∀ w f, workers w = some f → Valid id f

private theorem replace_index (workers : Workers) (who : Nat) (v : Option Cursor) :
    indices (place workers who v) = assign (indices workers) who (v.bind Cursor.index) := by
  funext w
  by_cases eq : w = who <;> simp [indices,place,assign,eq]

private theorem same_index (workers : Workers) (who : Nat) (v : Option Cursor)
    (same : v.bind Cursor.index = indices workers who) :
    indices (place workers who v) = indices workers := by
  rw [replace_index,same]
  funext w
  by_cases eq : w = who <;> simp [assign,eq]

private theorem align {id : Nat} (h : Aligned id workers) (added : ∀ f, new = some f → Valid id f) :
    Aligned id (place workers who new) := by
  intro w f present
  unfold place at present
  split at present
  · exact added _ present
  · exact h _ _ present

/-- Interleave all participants in one arena. Local instructions operate on
    the current frame. Foreign calls are modeled at the return boundary and
    cannot receive either register. The only mutable shared state modeled
    here is the arena, updated by the exact Reference destination operations. -/
inductive Schedule (id n : Nat) :
    Workers → List Nat → List (Nat × Value) → Array (Cell Value) → Prop where
  | empty : Schedule id n (fun _ => none) [] [] (Array.replicate n .vacant)
  | start (prior : Schedule id n workers actors fills cells) (free : workers who = none)
      (entry : f.frame.pc = 0) (valid : Valid id f)
      (checked : f.profile.accepts child false = true) :
      Schedule id n (place workers who (some f)) actors fills cells
  | localStep (prior : Schedule id n workers actors fills cells) (current : workers who = some f)
      (step : Transport f g) (edge : g.held = f.held) :
      Schedule id n (place workers who (some g)) actors fills cells
  | arena (prior : Schedule id n workers actors fills cells) (current : workers who = some f)
      (checked : f.profile.accepts child gives = true)
      (ins : f.frame.proc.code[f.frame.pc]? = some (.step (.destination op) yes no))
      (before : (m : Memory).arenas[id]? = some cells)
      (ran : runOp policy f.frame.slots m (.destination op) = .ok out)
      (after : out.mem.arenas[id]? = some next) :
      Schedule id n (place workers who (some (f.next (if out.ok then yes else no) out.slots)))
        (who :: actors) ((publication f.frame.slots op).toList ++ fills) next
  | retire (prior : Schedule id n workers actors fills cells) (current : workers who = some f)
      (ret : f.frame.proc.code[f.frame.pc]? = some (.ret ok))
      (checked : f.profile.accepts child false = true) :
      Schedule id n (place workers who none) actors fills cells

variable {id : Nat}

theorem Schedule.projects (path : Schedule id n workers actors fills cells) :
    Aligned id workers ∧ Run id (Array.replicate n .vacant) (fun _ => none) actors fills cells (indices workers) := by
  induction path with
  | empty => exact ⟨by simp [Aligned],.start⟩
  | start prior free entry valid checked ih =>
    obtain ⟨aligned,run⟩ := ih
    have freeAtEntry := (Bool.and_eq_true_iff.mp checked).1
    have vacant := valid.index_free (by simpa [Cursor.held,entry,Cursor.profile] using freeAtEntry)
    refine ⟨align aligned (by simpa using valid),?_⟩
    rwa [same_index _ _ _ (by simp [indices,free,vacant])]
  | localStep prior cur step edge ih =>
    obtain ⟨aligned,run⟩ := ih
    obtain ⟨valid,same⟩ := step.carries (aligned _ _ cur) edge
    refine ⟨align aligned (by simpa using valid),?_⟩
    rwa [same_index _ _ _ (by simp [indices,cur,same])]
  | arena prior cur checked ins before ran after ih =>
    obtain ⟨aligned,run⟩ := ih
    obtain ⟨site,origin,valid⟩ := (aligned _ _ cur).step before ran (Profile.act checked ins _)
    refine ⟨align aligned (by simpa using valid),?_⟩
    rw [replace_index]
    exact run.step site origin before (by simp [indices,cur,Cursor.index]) ran after
  | retire prior cur ret checked ih =>
    obtain ⟨aligned,run⟩ := ih
    have vacant := (aligned _ _ cur).index_free (Profile.returned checked ret)
    refine ⟨align aligned (by simp),?_⟩
    rwa [same_index _ _ _ (by simp [indices,cur,vacant])]

/-- Any actual destination instruction in a covered participant extends
    the schedule at precisely the interpreter's successor. -/
theorem Schedule.advance (path : Schedule id n workers actors fills cells) (cur : workers who = some f)
    (checked : f.profile.accepts child gives = true)
    (ins : f.frame.proc.code[f.frame.pc]? = some (.step (.destination op) yes no))
    (before : (m : Memory).arenas[id]? = some cells)
    (ran : Machine.advance program policy f.frame stack m = .ok (.next g stack' mem)) :
    ∃ next, mem.arenas[id]? = some next ∧
      Schedule id n (place workers who (some ⟨g,f.regs⟩)) (who :: actors)
        ((publication f.frame.slots op).toList ++ fills) next := by
  obtain ⟨out,raw,successor⟩ := machine_step ins ran
  cases successor
  obtain ⟨site,origin,_⟩ := (path.projects.1 _ _ cur).step before raw (Profile.act checked ins _)
  obtain ⟨next,after,_⟩ := Destination.projects site origin before raw
  exact ⟨next,after,path.arena cur checked ins before raw after⟩

/-- The invariant holds at every prefix, including inside a helper. -/
theorem Schedule.in_flight (path : Schedule id n workers actors fills cells) :
    Covers cells (indices workers) := (path.projects.2.sound (empty_covers n)).1

/-- The ordinary exits of the checked workers prove that no position is
    reserved at recovery. No premise about ticket settlement is needed. -/
theorem Schedule.finished (path : Schedule id n workers actors fills cells)
    (joined : ∀ w, workers w = none)
    (origin : liveAt s owner = .ok (.opaque "destinations" id))
    (present : (m : Memory).arenas[id]? = some cells) (bound : dst < s.size)
    (executed : runOp policy s m (.destination (.finish dst owner)) = .ok out) :
    Recovered id dst n fills cells out := by
  exact path.projects.2.finished (by simp [indices,joined]) origin present bound executed

end Vive.Core.Destination.Worker
