-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Resolution

/-!
# Finite prefixes of the parsed native driver

The driver fixes the result of pthread creation and obtains a task
selector at each turn. A stopped thread stays stopped at larger budgets.
A quiet thread stays at the same request for every selector.
-/
namespace Vive.C.Service.Body.Scheduling


open Runtime.Service (RunOptions)

def walk (defs : Definitions) (cfg : RunOptions) (started : Bool) (ticks : Nat → Nat) (start count : Nat) (s : State) :=
  (driver defs (fun i => (ticks i,started))).walk cfg start count (some s)

variable {defs : Definitions} {cfg : RunOptions} {started : Bool} {ticks : Nat → Nat}

@[simp] theorem walk_zero : walk defs cfg started ticks i 0 s = some s := rfl

theorem walk_stopped (last : s.1.stopped) : walk defs cfg started ticks i n s = some s := by
  cases n <;> simp [walk,Driver.walk,driver,last]

theorem take (alive : s.1.stopped = false) (ran : attempt defs cfg started s (ticks i) = some t) :
    walk defs cfg started ticks i (k+1) s = walk defs cfg started ticks (i+1) k (t.apply s) := by
  simp only [walk,Driver.walk,driver,alive,Bool.false_eq_true,if_false,fired ran]

theorem Quiet.walk (idle : Quiet defs cfg started s) : walk defs cfg started ticks i k s = some s := by
  cases alive : s.1.stopped
  · induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [take alive (idle _),Turn.apply,ih]
  · exact walk_stopped alive

theorem Resolves.walk (ok : Resolves defs cfg started goal n s) :
    ∃ t, walk defs cfg started ticks i k s = some t ∧ Resolves defs cfg started goal n t := by
  induction k generalizing i s with
  | zero => exact ⟨_,rfl,ok⟩
  | succ k ih =>
    cases alive : s.1.stopped
    · obtain ⟨turn,now⟩ := ok.valid (ticks i)
      rw [take alive now]
      cases turn with
      | still => exact ih ok
      | move t => exact ih (ok.after ⟨ticks i,now⟩)
    · exact ⟨s,walk_stopped alive,ok⟩

theorem Resolves.reached (ok : Resolves defs cfg started goal n s)
    (seen : Scheduling.walk defs cfg started ticks i k s = some t) : Resolves defs cfg started goal n t := by
  obtain ⟨u,h,next⟩ := ok.walk
  cases Option.some.inj (seen.symm.trans h)
  exact next

def Shifts (defs : Definitions) (cfg : RunOptions) (started : Bool) (ticks : Nat → Nat)
    (i d : Nat) (s t : State) :=
  ∀ n, walk defs cfg started ticks i (d+n) s = walk defs cfg started ticks (i+d) n t

theorem shift_one (now : attempt defs cfg started s (ticks i) = some (.move t)) :
    Shifts defs cfg started ticks i 1 s t := by
  have move : Advances defs cfg started s t := ⟨_,now⟩
  intro n
  rw [Nat.add_comm 1,take move.running now]
  rfl

/-- If a future selector enables a move in the current state, the
    first moving turn occurs no later. Its suffix is exactly the
    shifted driver run from the corresponding successor. -/
theorem first (valid : Valid defs cfg started s)
    (future : attempt defs cfg started s (ticks (i+gap)) = some (.move target)) :
    ∃ d, d ≤ gap+1 ∧ ∃ t, Advances defs cfg started s t ∧ Shifts defs cfg started ticks i d s t := by
  have moving : Advances defs cfg started s target := ⟨_,future⟩
  induction gap generalizing i with
  | zero => exact ⟨1,by omega,target,⟨_,future⟩,shift_one future⟩
  | succ gap ih =>
    obtain ⟨turn,now⟩ := valid (ticks i)
    cases turn with
    | move t => exact ⟨1,by omega,t,⟨_,now⟩,shift_one now⟩
    | still =>
      rw [show i+(gap+1) = i+1+gap by omega] at future
      obtain ⟨d,bound,t,go,run⟩ := ih future
      refine ⟨d+1,by omega,t,go,fun n => ?_⟩
      rw [show d+1+n = d+n+1 by omega,take moving.running now,Turn.apply,run]
      rw [show i+1+d = i+(d+1) by omega]

end Vive.C.Service.Body.Scheduling
