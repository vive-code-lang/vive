-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Recording

/-!
# Executing a marked schedule

The reader records every selected decision and stops at the
same state as the ordinary driver. Its event list is exactly
the one in the corresponding relational trace.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Recording
open Vive.Runtime.Service (RunOptions)

def read (mark : State → Nat × Bool → α) (defs : Definitions) (cfg : RunOptions) (how : Starts) (ticks : Nat → Nat)
    (i k : Nat) (s : State) : Option (List α × State) :=
  match k with
  | 0 => some ([],s)
  | n+1 => do
    if s.1.stopped then return ([],s)
    let pick := how.select (ticks i)
    let t ← (step defs pick.1 pick.2 s).run cfg
    let (es,u) ← read mark defs cfg how ticks (i+1) n t
    return (mark s pick::es,u)

theorem Flow.read {mark : State → Nat × Bool → α} (log : Flow mark defs cfg how ticks i k s es t) :
    Recording.read mark defs cfg how ticks i k s = some (es,t) := by
  induction log with
  | empty => rfl
  | done h => simp [Recording.read,h]
  | step live first _ ih => simp [Recording.read,live,first,ih]

end Recording

end Vive.C.Service.Body.Scheduling
