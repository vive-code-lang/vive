-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder
import Vive.Core.Typing.Positions.Assignments
import Vive.Core.Check.Join.Writes

/-! Definite occupancy is preserved by source joins and by retiring a window. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

theorem present (s : SlotState) : occupied s ↔ s.present = some true := by cases s <;> simp [occupied,SlotState.present]

private theorem present_of_reader (s : SlotState) (h : reader s) : occupied s := by
  cases s <;> first | rfl | contradiction

private theorem unrooted (held : occupied s) (settled : Check.settled s) : s = .live := by
  obtain ⟨none_,known⟩ := Check.settled_iff.mp settled
  cases s <;> first | contradiction | rfl | skip
  rename_i src
  cases src <;> contradiction

theorem chosen {slots : Array Slot} {i : Nat} (pick : Check.Join.choose slots i a b = .ok v)
    (left : Check.Mergeable slots[i]! slots.size a) (right : Check.Mergeable slots[i]! slots.size b)
    (l : occupied a) (r : occupied b) : occupied v := by
  rcases (Check.Join.chosen pick).1 with same | ⟨can,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,plain,_⟩
  · exact same ▸ l
  · rw [unrooted l (left.quiet can).2,unrooted r (right.quiet can).2] at pick
    simp [Check.Join.choose] at pick
  · rfl
  exact present_of_reader v plain.1

theorem merged {i : Nat} (inside : i < slots.size) (left : Check.MergeableFrame slots a)
    (right : Check.MergeableFrame slots b) (l : occupied a[i]!) (r : occupied b[i]!)
    (merge : Check.joinLive slots a b = .ok out) : occupied (out.getD a)[i]! :=
  chosen ((Check.joinLive_selected left.1 merge).2.2 i inside) (left.2 _ inside) (right.2 _ inside) l r

theorem promoted (s : Frame) (i : Nat) (yes : occupied s[i]!) : occupied (promote s ending i) := by
  have live : occupied (s[i]?.getD .vacant) := by
    cases found : s[i]? <;> simpa [getElem!_def,found] using yes
  unfold promote WindowOrigins.update
  split
  · cases WindowOrigins.sources s ending i with
    | nil => rfl
    | cons head tail => cases tail <;> rfl
  exact live

theorem retired (g : Env) (s : Frame) (op : Vive.Core.Op) (i : Nat) (yes : occupied s[i]!) :
    occupied (retire g s op)[i]! := by
  rcases retire_at g s op i with same | ⟨_,at_⟩
  · simpa [getElem!_def,same] using yes
  simpa [getElem!_def,at_] using promoted (ending:=endingSlots op) s i yes

theorem initially {d : Proc} {i : Nat} (init : d.slots[i]?.map (·.live) = some true) : occupied (entry (env p d plan))[i]! := by
  obtain ⟨s,found,yes⟩ := Option.map_eq_some'.mp init
  let g := env p d plan
  have slot : g.slots[i]? = some s := by simpa [g,env] using found
  change occupied (entry g)[i]! = true
  simp only [getElem!_def,entry,Array.getElem?_mapIdx,slot,Option.map_some,yes,if_true]
  change occupied (if s.live then (g.roots i).elim .live .loan else .vacant) = true
  rw [yes]
  cases g.roots i <;> rfl

end ViveProofs.Optimization.Naming
