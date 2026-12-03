-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.PrivateInputs

/-! A scheduling flag certifies actual queue membership. During a
    wake, every subscriber becomes queued, including those skipped
    by the insertion loop because their flag was already set. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

open PrivateInputs (Agenda Pending)

abbrev Queue := List Nat × Array Bool
def Sound (q : Queue) := ∀ i : Nat, q.2[i]! → i ∈ q.1

def queue (a : Agenda) : Queue := (a.todo,a.scheduled)
def Scheduled (a : Agenda) := Sound (queue a)

private theorem flag (flags : Array Bool) (i : Nat) : flags[i]! = flags[i]?.getD false := by
  by_cases h : i < flags.size
  · rw [getElem!_pos flags i h,getElem?_pos flags i h];rfl
  · rw [getElem!_neg flags i h,getElem?_neg flags i h];rfl

theorem initial_flags (count : Nat) : Sound (List.range count,Array.replicate count true) := by
  intro i seen
  simp only [flag,Array.getElem?_replicate] at seen
  split at seen <;> simp_all

private theorem set (flags : Array Bool) (i j : Nat) (v : Bool) :
    (flags.set! i v)[j]! = true ↔ (i = j ∧ i < flags.size ∧ v = true) ∨ (i ≠ j ∧ flags[j]! = true) := by
  rw [flag,flag,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst j
    by_cases h : i < flags.size <;> simp [h]
  · simp [e]

theorem removed (h : Sound (i::rest,flags)) : Sound (rest,flags.set! i false) := by
  intro j hit
  rcases (set ..).mp hit with ⟨_,_,e⟩ | ⟨ne,old⟩
  · cases e
  · exact (List.mem_cons.mp (h j old)).resolve_left ne.symm

private def enqueue (q : Queue) (i : Nat) :=
  let (todo,flags) := q
  if flags[i]! then q else (i::todo,flags.set! i true)

private theorem added (q : Queue) (i : Nat) :
    q.1 ⊆ (enqueue q i).1 ∧ (Sound q → Sound (enqueue q i) ∧ i ∈ (enqueue q i).1) := by
  unfold enqueue
  dsimp only
  split
  · rename_i hit
    exact ⟨fun _ mem => mem,fun h => ⟨h,h i hit⟩⟩
  · refine ⟨fun _ mem => .tail _ mem,fun h => ⟨?_,.head _⟩⟩
    intro j seen
    rcases (set ..).mp seen with ⟨rfl,_⟩ | ⟨_,old⟩
    · exact .head _
    · exact .tail _ (h j old)

structure Woken (q z : Queue) (waiters : List Nat) : Prop where
  retains : q.1 ⊆ z.1
  flags : Sound q → Sound z
  ready : Sound q → waiters ⊆ z.1

private theorem schedule (q : Queue) (waiters : List Nat) : Woken q (waiters.foldl enqueue q) waiters := by
  induction waiters generalizing q with
  | nil => exact ⟨fun _ m => m,id,by simp⟩
  | cons i xs ih =>
    obtain ⟨keep,step⟩ := added q i
    have more := ih (enqueue q i)
    refine ⟨fun _ mem => more.retains (keep mem),fun h => more.flags (step h).1,?_⟩
    intro h k seen
    obtain ⟨state,installed⟩ := step h
    rcases List.mem_cons.mp seen with rfl | mem
    · exact more.retains installed
    · exact more.ready state mem

abbrev Readers := Std.HashSet Nat
def readers (a : Agenda) (v : Var) : Readers := a.watch.getD v {}

theorem wake (p : Pending old) (r : Var) :
    Woken (queue p.queue) (queue (p.wake r).queue) (readers p.queue r).toList := by
  unfold Pending.wake readers
  dsimp only
  split
  · rename_i absent
    simp only [Std.HashMap.getD_eq_getD_getElem?,absent,Option.getD_none]
    exact ⟨fun _ m => m,id,fun _ _ impossible => (Std.HashSet.not_mem_empty (Std.HashSet.mem_toList.mp impossible)).elim⟩
  · rename_i deps present
    simp only [Std.HashMap.getD_eq_getD_getElem?,present,Option.getD_some,Std.HashSet.fold_eq_foldl_toList]
    exact schedule _ deps.toList

end ViveProofs.Inference.Discovery.Watching
