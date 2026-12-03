-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Frame

/-! A checked guard selects the last job of the current prefix.
    That ticket is vacant, so the actual claim succeeds and
    removes exactly one position from the unstarted prefix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

structure Selected (r start : Request) (s : Scene) (cs : Ledger) : Prop where
  same : r.jobs = s.jobs
  cap : r.capacity = start.capacity
  last : r.index.toNat + 1 = s.jobs.size
  item : start.jobs[r.index.toNat]? = some r.item
  fresh : s.cells[r.index.toNat]? = some .vacant
  unused : jobsAt r.index.toNat cs = []
  exclusive : held cs = []

theorem Sound.select (sound : Sound f start raised s (.checked r 0::cs)) (has : r.more) :
    Selected r start s cs := by
  obtain ⟨eq,empty⟩ := sound.exclusive (v := r.original) rfl
  obtain ⟨cap,jobs⟩ := Value.buffer.inj eq
  have n := r.index_toNat has
  have pos : 0 < r.jobs.size := of_decide_eq_true has
  rw [jobs] at n pos
  have hi : r.index.toNat < s.jobs.size := by omega
  obtain ⟨unused,fresh⟩ := sound.reachable hi
  refine ⟨jobs,cap,by omega,?_,fresh,unused,empty⟩
  rw [←sound.kept hi,←jobs]
  exact r.selected has

def take (s : Scene) (i : Nat) : Scene := ⟨s.jobs.pop,s.cells.setIfInBounds i .reserved,s.flag⟩

theorem Sound.take (sound : Sound f start raised s (.checked r 0::cs)) (sel : Selected r start s cs) :
    Sound f start raised (take s r.index.toNat) (.reserved r::cs) := by
  have last := sel.last
  refine ⟨sound.smaller,fun q => (sound.head.2 q rfl).elim,.inr ?_,?_,?_,?_⟩
  · change r.rest :: held cs = _
    rw [sel.exclusive,Request.rest,sel.cap,sel.same]; rfl
  · intro i
    change Position _ _ s.flag (decide (i < s.jobs.pop.size)) _ _ (s.cells.setIfInBounds r.index.toNat .reserved)[i]?
    rw [Array.size_pop]
    by_cases hit : r.index.toNat = i
    · subst i
      have bound := (Array.getElem?_eq_some_iff.mp sel.fresh).1
      have issue : jobsAt r.index.toNat (.reserved r :: cs) = [r.item] := by
        simp only [jobsAt,List.filterMap_cons,pending,↓reduceIte]
        exact congrArg (List.cons _) sel.unused
      rw [sel.item,issue,decide_eq_false (show ¬r.index.toNat < s.jobs.size-1 by omega)]
      simpa [bound] using (Position.ticket (f := f) (job := r.item))
    · have before : i < s.jobs.size-1 ↔ i < s.jobs.size := by omega
      rw [Array.getElem?_setIfInBounds_ne hit]
      simp only [before,jobsAt,List.filterMap_cons,pending,hit,↓reduceIte]
      exact sound.position i
  · intro x mem
    rcases List.mem_cons.mp mem with rfl|known
    · exact trivial
    · exact (sound.tail x known).advance _ (by simp [Inventory.take]) id
  · intro up
    rcases sound.cause up with yes|yes|yes
    · exact .inl yes
    · exact .inr (.inl yes)
    · exact .inr (.inr (yes.keep (.inr sel.fresh)))

theorem Coupled.available (sound : Coupled f u start raised s (.checked r 0::cs) m h) (has : r.more) :
    writable m start.pool r.index = some (take s r.index.toNat).cells := by
  simp [writable,sound.found,Destination.claim?,(sound.toSound.select has).fresh,Inventory.take]

theorem Coupled.accept (sound : Coupled f u start raised s (.checked r 0::cs) m h) (has : r.more)
    (sent : Update m h (.claim start.pool r.index ok) n k) :
    ok = true ∧ Coupled f u start raised (take s r.index.toNat) (.reserved r::cs) n k := by
  cases sent with
  | deny no => rw [sound.available has] at no; cases no
  | claim got =>
    rw [sound.available has] at got
    cases got
    exact ⟨rfl,sound.toSound.take (sound.toSound.select has),sound.toLocalized.stored,by simp [storeArena],sound.state⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
