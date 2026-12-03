-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Frame

/-! A worker carrying a ticket is the unique holder of a
    reservation for its original job. Publication replaces
    that reserved cell with the callback's tagged result. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

def receipt (r : Request) (ok : Bool) : Credit := if ok then .working r else .signalled r
def write (s : Scene) (i : Nat) (v : Value) : Scene := {s with cells := s.cells.setIfInBounds i (.filled v)}

private theorem ticket (i : Nat) :
    jobsAt i (receipt r ok::cs) = if r.index.toNat = i then r.item::jobsAt i cs else jobsAt i cs := by
  cases ok <;> split <;> rename_i eq <;> simp [jobsAt,receipt,List.filterMap_cons,pending,eq]

theorem Sound.heldTicket (sound : Sound f start raised s (receipt r ok::cs)) :
    decide (r.index.toNat < s.jobs.size) = false ∧ start.jobs[r.index.toNat]? = some r.item ∧
      jobsAt r.index.toNat cs = [] ∧ s.cells[r.index.toNat]? = some .reserved := by
  have pos := sound.position r.index.toNat
  simp only [ticket,↓reduceIte] at pos
  exact pos.owned

theorem Sound.publish (sound : Sound f start raised s (receipt r ok::cs)) (task : Computed f start.policy r.item ok v) :
    Sound f start raised (write s r.index.toNat (Lane.outcome ok v)) cs := by
  obtain ⟨no,item,unique,prev⟩ := sound.heldTicket
  have bound := (Array.getElem?_eq_some_iff.mp prev).1
  have failed : ok = false → s.flag = true := by rintro rfl; exact sound.head
  refine ⟨sound.unstarted,sound.fixed,?_,?_,?_,?_⟩
  · cases ok <;> exact sound.guard_
  · intro i
    change Position _ _ s.flag (decide (i < s.jobs.size)) _ _ (s.cells.setIfInBounds r.index.toNat _)[i]?
    by_cases hit : r.index.toNat = i
    · subst i
      rw [no,item,unique]
      simpa [bound] using (Position.ready task failed)
    · rw [Array.getElem?_setIfInBounds_ne hit]
      simpa only [ticket,if_neg hit] using sound.position i
  · exact fun x mem => (sound.tail x mem).advance _ (Nat.le_refl _) id
  · intro up
    rcases sound.cause up with yes|marked_|had
    · exact .inl yes
    · cases ok
      · exact .inr (.inr ⟨r.index.toNat,v,by simp [write,bound]⟩)
      · exact .inr (.inl marked_)
    · exact .inr (.inr (had.keep (.inl prev)))

theorem Coupled.publish (sound : Coupled f u start raised s (receipt r ok::cs) m h)
    (task : Computed f start.policy r.item ok v)
    (sent : Update m h (.fill start.pool r.index (Lane.outcome ok v)) n k) :
    Coupled f u start raised (write s r.index.toNat (Lane.outcome ok v)) cs n k := by
  cases sent
  refine ⟨sound.toSound.publish task,sound.toLocalized.stored,?_,?_⟩
  · simp [Lane.settle,Destination.settle,sound.found,write]
  · cases ok <;> exact sound.state

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
