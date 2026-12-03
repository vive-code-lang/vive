-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Steps

/-! When the right task waits on an initially clear token,
    the left task must signal between its last clear load
    and the first set load. The second signal follows
    that final load and records the right task's error. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open TaskGroup.Scheduled (Mark Effects)
open Cancellation (Registry put)
open Vive.Memory (Interleave)
variable {id_ a b : UInt64} {before after : Registry} {pair_ : Pair p q}

def stopped (id_ : UInt64) (tries : Nat) :=
  List.replicate tries (read id_ 0) ++ [set id_,read id_ 1,set id_]

private theorem emptyLeft (order : Interleave ([] : List Mark) ys xs) : xs = ys := by
  generalize eq : ([] : List Mark) = left at order
  induction order with
  | nil => rfl
  | left => cases eq
  | right _ ih => exact congrArg (List.cons _) (ih eq)

private theorem emptyRight (order : Interleave ys ([] : List Mark) xs) : xs = ys := by
  generalize eq : ([] : List Mark) = right at order
  induction order with
  | nil => rfl
  | right => cases eq
  | left _ ih => exact congrArg (List.cons _) (ih eq)

private theorem seen (h : Steps id_ flag (read id_ value_ :: xs) z) : value_ = flag ∧ Steps id_ flag xs z := by
  cases h with | read more => exact ⟨rfl,more⟩

private theorem set_ (h : Steps id_ flag (set id_ :: xs) z) : Steps id_ 1 xs z := by
  cases h with | set more => exact more

private theorem last (it : Steps id_ 0 (loads id_ tries v ++ [set id_]) z) : v = 0 := by
  induction tries with
  | zero => exact (seen it).1
  | succ n ih => exact ih (seen it).2

private theorem caused (setBit : v ≠ 0) (it : Steps id_ 0 xs z)
    (order : Interleave [set id_] (loads id_ tries v ++ [set id_]) xs) : v = 1 ∧ xs = stopped id_ tries := by
  induction tries generalizing xs with
  | zero =>
    cases order with
    | left order =>
      rw [emptyLeft order] at it ⊢
      have eq := (seen (set_ it)).1
      exact ⟨eq,by rw [eq]; rfl⟩
    | right order => exact (setBit (seen it).1).elim
  | succ n ih =>
    cases order with
    | left order =>
      rw [emptyLeft order] at it
      have bad : (0 : UInt64) = 1 := (seen (set_ it)).1
      cases bad
    | right order =>
      obtain ⟨eq,worked⟩ := ih (seen it).2 order
      refine ⟨eq,?_⟩
      rw [worked]; rfl

theorem Checks.trigger (h : Checks id_ 0 xs) (trace : Steps id_ 0 log z)
    (order : Interleave (request id_ (status a)) (xs ++ [set id_]) log) :
    a = 0 ∧ ∃ n, log = stopped id_ n := by
  cases h with
  | ready bad => cases bad
  | observed up =>
    by_cases yes : a = 0
    · subst a; exact ⟨rfl,_,(caused up trace order).2⟩
    · simp [request,status,yes] at order
      rw [emptyLeft order] at trace
      exact (up (last trace)).elim

theorem Checks.immediate (h : Checks id_ b xs) (started : b ≠ 0)
    (order : Interleave (request id_ (status a)) (xs ++ request id_ (status b)) log) :
    log = request id_ (status a) := by
  cases h with
  | observed => exact (started rfl).elim
  | ready ok =>
    have eq : request id_ (status b) = [] := by simp [request,ok]
    rw [eq] at order
    exact emptyRight order

end Vive.Core.Reference.Library.TaskPair.Cooperative
