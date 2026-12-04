-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Trajectories

/-!
# Traces marked by an observer of parsed worker states

Each live turn records the observer's mark at the selected lane.
The chronological list follows the exact decisions used by the
native driver. Exhaustion and process termination end the trace.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Recording

open Vive.Runtime.Service (RunOptions)

inductive Trace (mark : State → Nat → α) (defs : Definitions) (cfg : RunOptions) (how : Starts) (ticks : Nat → Nat) :
    Nat → Nat → State → List α → State → Prop where
  | empty : Trace mark defs cfg how ticks i 0 s [] s
  | done (stop_ : s.1.stopped) : Trace mark defs cfg how ticks i (k+1) s [] s
  | step (live : s.1.stopped = false) (first : (Scheduling.step defs (how.select (ticks i)).1 (how.select (ticks i)).2 s).run cfg = some t)
      (more : Trace mark defs cfg how ticks (i+1) k t es z) :
      Trace mark defs cfg how ticks i (k+1) s (mark s (how.select (ticks i)).1::es) z

private theorem take_ {how : Starts} (live : s.1.stopped = false) (first : (step defs (how.select (ticks i)).1 (how.select (ticks i)).2 s).run cfg = some t) :
    walk defs cfg how ticks i (k+1) s = walk defs cfg how ticks (i+1) k t := by
  simp only [walk,Driver.walk,driver,live,Bool.false_eq_true,if_false,first]

variable {defs : Definitions} {cfg : RunOptions} {ticks : Nat → Nat} {how : Starts}

theorem Trace.visited {mark : State → Nat → α} (trace : Trace mark defs cfg how ticks i k s es t) : walk defs cfg how ticks i k s = some t := by
  induction trace with
  | empty => rfl
  | done h => exact walk_stopped h
  | step live first _ ih => rw [take_ live first,ih]

theorem points (mark : State → Nat → α) (ok : Resolves defs cfg how goal n s) (i k : Nat) :
    ∃ es t, Trace mark defs cfg how ticks i k s es t := by
  induction k generalizing i s with
  | zero => exact ⟨_,_,.empty⟩
  | succ k ih =>
    cases live : s.1.stopped
    · obtain ⟨t,first,next⟩ := ok.tick (ticks i)
      obtain ⟨es,z,tail⟩ := ih next (i+1)
      exact ⟨_,_,.step live first tail⟩
    · exact ⟨_,_,.done live⟩

end Recording

end Vive.C.Service.Body.Scheduling
