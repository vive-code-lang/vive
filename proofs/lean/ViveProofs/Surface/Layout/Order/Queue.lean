-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Layout.Values

/-! Notifications decrement outstanding incoming edges. A node occurs
    exactly once in the queue when its counter reaches zero. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

def frequency (n : Nat) := if n = 0 then 1 else 0

structure Waiting (q : Queue) (k : String) (remaining : Nat) : Prop where
  pending : q.pending[k]? = some remaining
  frequency : q.ready.toList.count k = frequency remaining

private theorem notify_other (h : Waiting q k n) (ne : key ≠ k) : Waiting (q.notify key) k n := by
  constructor
  · simpa [Queue.notify,Queue.schedule,Std.HashMap.getElem?_insert,ne] using h.pending
  · unfold Queue.notify Queue.schedule
    dsimp only
    split <;> simpa [ne] using h.frequency

private theorem notify_self (h : Waiting q k n) (positive : 0 < n) : Waiting (q.notify k) k (n-1) := by
  have eq : q.pending[k]! = n := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,h.pending]
    rfl
  have none : q.ready.toList.count k = 0 := by simpa [frequency,Nat.ne_of_gt positive] using h.frequency
  unfold Queue.notify
  rw [eq]
  constructor
  · simp [Queue.schedule]
  · by_cases zero : n-1 = 0 <;> simp [Queue.schedule,frequency,zero,none]

theorem Waiting.decrement (h : Waiting q k n) (keys : List String) (bound : keys.count k ≤ n) :
    Waiting (keys.foldl Queue.notify q) k (n-keys.count k) := by
  induction keys generalizing q n with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons,List.count_cons]
    rw [List.count_cons] at bound
    by_cases eq : x = k
    · subst x
      simp only [beq_self_eq_true,if_true] at bound ⊢
      have cut := ih (notify_self h (by omega)) (by omega)
      rwa [show n-1-xs.count k = n-(xs.count k+1) by omega] at cut
    · simp only [beq_iff_eq,eq,if_false,Nat.add_zero] at bound ⊢
      exact ih (notify_other h eq) bound

private theorem append (xs : List String) (q : Queue) :
    ∃ tail, (xs.foldl Queue.notify q).ready.toList = q.ready.toList ++ tail := by
  induction xs generalizing q with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨tail,eq⟩ := ih (q.notify x)
    rw [List.foldl_cons,eq]
    unfold Queue.notify Queue.schedule
    dsimp only
    split
    · exact ⟨x :: tail, by simp⟩
    · exact ⟨tail, rfl⟩

theorem release_append (ps k) (q : Queue) : ∃ tail, (q.release ps k).ready.toList = q.ready.toList ++ tail :=
  append _ _

end ViveProofs.Surface.Layout.Order
