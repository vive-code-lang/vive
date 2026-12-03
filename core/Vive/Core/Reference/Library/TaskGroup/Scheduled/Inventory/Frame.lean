-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Ledger

/-! Facts stable under a shorter queue, a raised cancellation
    flag and changes to an unfilled slot. The original array
    determines every remaining job by its position. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

theorem Evidence.advance (fact : Evidence s raised c) (next : Scene) (count : next.jobs.size ≤ s.jobs.size)
    (flag : s.flag = true → next.flag = true) : Evidence next raised c := by
  cases c <;> first | exact fact | skip
  · exact ⟨fun set_ => flag (fact.1 set_),fact.2⟩
  · exact flag fact
  · exact fact.imp (fun eq => by omega) flag

theorem Failed.keep {cells : Cells} (bad : Failed cells)
    (prior : cells[i]? = some .reserved ∨ cells[i]? = some .vacant) : Failed (cells.setIfInBounds i val) := by
  obtain ⟨j,v,found⟩ := bad
  have other : i ≠ j := by
    rintro rfl
    rcases prior with a|a <;> cases found.symm.trans a
  exact ⟨j,v,by rw [Array.getElem?_setIfInBounds_ne other,found]⟩

theorem Sound.bound (sound : Sound f start raised s cs) : s.jobs.size ≤ start.jobs.size := by
  have size := congrArg Array.size sound.unstarted
  simp only [Array.size_extract,Nat.sub_zero] at size
  omega

theorem Sound.kept (sound : Sound f start raised s cs) (hi : i < s.jobs.size) :
    s.jobs[i]? = start.jobs[i]? := by
  have eq := congrArg (fun xs => xs[i]?) sound.unstarted
  simpa only [Array.getElem?_extract,Nat.min_eq_left sound.bound,Nat.sub_zero,Nat.zero_add,if_pos hi] using eq

theorem Sound.smaller (sound : Sound f start raised s cs) :
    s.jobs.pop = start.jobs.extract 0 s.jobs.pop.size := by
  have top := sound.bound
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract,Array.size_pop,Nat.min_eq_left (show s.jobs.size-1 ≤ start.jobs.size by omega),
    Nat.sub_zero,Nat.zero_add,Array.getElem?_pop]
  split
  · exact sound.kept (by omega)
  · rfl

theorem Position.unused (at_ : Position f policy flag true job issued stage) : issued = [] ∧ stage = some .vacant := by
  cases at_
  exact ⟨rfl,rfl⟩

theorem Position.owned (at_ : Position f policy flag fresh job (v::issued) stage) :
    fresh = false ∧ job = some v ∧ issued = [] ∧ stage = some .reserved := by
  cases at_
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Sound.reachable (sound : Sound f start raised s cs) (has : i < s.jobs.size) :
    jobsAt i cs = [] ∧ s.cells[i]? = some .vacant := by
  have at_ := sound.position i
  rw [decide_eq_true has] at at_
  exact at_.unused

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
