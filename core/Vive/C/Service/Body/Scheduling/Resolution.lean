-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Choices

/-!
# Resolution under arbitrary worker choices

The stock schedule has a finite remaining budget. Each moving turn
reduces this budget by at least the current selector period. A turn without
work keeps the entire state. Every state at which no worker can perform
work satisfies the given predicate, which can assert a particular
completed report or a stranded native scope.
-/
namespace Vive.C.Service.Body.Scheduling


open Runtime.Service (RunOptions)

/-- Conditions on every reached state and on quiescent outcomes. -/
structure Goal where
  finish : State → Bool
  always : State → Bool := fun _ => true

instance : Coe (State → Bool) Goal where
  coe finish := {finish}

inductive Resolves (defs : Definitions) (cfg : RunOptions) (started : Starts) (goal : Goal) :
    Nat → State → Prop where
  | settled (safe : goal.always s) (all : Quiet defs cfg started s) (ok : goal.finish s) : Resolves defs cfg started goal n s
  | work (safe : goal.always s) (valid : Valid defs cfg started s) (ready : ∃ t, Advances defs cfg started s t)
      (next : ∀ t, Advances defs cfg started s t → Resolves defs cfg started goal n t) :
      Resolves defs cfg started goal (s.1.width+n) s

variable {defs : Definitions} {cfg : RunOptions} {started : Starts} {goal : Goal}

theorem Quiet.never (quiet : Quiet defs cfg started s) (move : Advances defs cfg started s t) : False := by
  obtain ⟨tick,h⟩ := move
  rw [quiet tick] at h
  cases h

theorem Advances.running (move : Advances defs cfg started s t) : s.1.stopped = false := by
  cases st : s.1.stopped
  · rfl
  · exact ((stopped st).never move).elim

namespace Resolves
variable (ok : Resolves defs cfg started goal n s)
include ok

theorem invariant : goal.always s := by
  cases ok <;> assumption

theorem valid : Valid defs cfg started s := by
  cases ok with
  | settled _ quiet _ => exact fun tick => ⟨_,quiet tick⟩
  | work _ good _ _ => exact good

theorem extra (m : Nat) : Resolves defs cfg started goal (n+m) s := by
  induction ok with
  | settled safe quiet out => exact .settled safe quiet out
  | work safe good ready _ ih =>
    rw [Nat.add_assoc]
    exact .work safe good ready ih

theorem mono (room : n ≤ k) : Resolves defs cfg started goal k s := by
  have more := ok.extra (k-n)
  rwa [Nat.add_sub_of_le room] at more

theorem quiet_result (q : Quiet defs cfg started s) : goal.finish s := by
  cases ok with
  | settled _ _ out => exact out
  | work _ _ ready _ =>
    obtain ⟨_,next⟩ := ready
    exact (q.never next).elim

theorem final (last : s.1.stopped) : goal.finish s := ok.quiet_result (stopped last)

theorem after (moved : Advances defs cfg started s t) : Resolves defs cfg started goal n t := by
  cases ok with
  | settled _ q _ => exact (q.never moved).elim
  | work _ _ _ next => exact (next t moved).mono (by omega)

theorem tick (i : Nat) : ∃ t, (step defs (started.select i).1 (started.select i).2 s).run cfg = some t ∧ Resolves defs cfg started goal n t := by
  obtain ⟨turn,h⟩ := ok.valid i
  refine ⟨turn.apply s,fired h,?_⟩
  cases turn with
  | still => exact ok
  | move t => exact ok.after ⟨i,h⟩

end Resolves

end Vive.C.Service.Body.Scheduling
