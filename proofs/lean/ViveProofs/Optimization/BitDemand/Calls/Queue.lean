-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Rounds

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

def Indexed (q : Queue) := ∀ k, q.queued.contains k → k ∈ q.items

def pop (q : Queue) (name : String) (tail : List String) : Queue := ⟨tail,q.queued.erase name⟩

theorem Indexed.initial (names : Members) : Indexed ⟨names.toList,names⟩ :=
  fun _ has => Std.HashSet.mem_toList.mpr has

theorem Indexed.pop (ok : Indexed q) (head : q.items = name :: rest) : Indexed (Calls.pop q name rest) := by
  intro k present
  have has : k ∈ q.queued.erase name := present
  obtain ⟨ne,in_⟩ := Std.HashSet.mem_erase.mp has
  have here := ok k in_
  simp [head] at here
  exact here.resolve_left (fun eq => by subst k; simp at ne)

theorem Indexed.push (ok : Indexed q) (k : String) : Indexed (q.push k) := by
  unfold Queue.push
  split
  · exact ok
  · intro n hit
    rcases Std.HashSet.mem_insert.mp hit with eq | old
    · simp [eq_of_beq eq]
    · exact .tail _ (ok _ old)

private theorem items (ok : Indexed q) (k n : String) : n ∈ (q.push k).items ↔ n ∈ q.items ∨ n = k := by
  unfold Queue.push
  split
  · rename_i present
    exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ ok _ present)⟩
  · simp [or_comm]

theorem Indexed.schedule (ok : Indexed q) (news : List String) : Indexed (news.foldl Queue.push q) := by
  induction news generalizing q with
  | nil => exact ok
  | cons k _ ih => exact ih (ok.push k)

theorem scheduled (ok : Indexed q) (news : List String) (key : String) :
    key ∈ (news.foldl Queue.push q).items ↔ key ∈ q.items ∨ key ∈ news := by
  induction news generalizing q with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons,ih (ok.push n),items ok,List.mem_cons,or_assoc]

end ViveProofs.Optimization.BitDemand.Calls
