-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Bind
import Vive.Core.Reference.Interleaving.Launch

namespace Vive.Core.Reference.Interleaving.CallTree
open scoped Vive.Core.Result
open Scheduler (Activation)

/-- A successful primitive in this set also runs in the scheduler.
    The bank updates are independent of the saved calls. -/
def serial : Op → Bool
  | .alloc .. | .fromWords .. | .reserve .. | .joinStart | .choice | .bank .. | .protocol .. => false
  | _ => true

theorem serial_run {a : Activation} (ordinary : serial op)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : runOp policy a.frame.slots w.memory op = .ok out) :
    ∃ banks, ∀ stack saved, Scheduler.active p cfg policy {a with stack,saved} w = .ok
      (.active {a with frame := {a.frame with pc := if out.ok then y else n, slots := out.slots}, banks, stack, saved},
       {w with memory := out.mem}) := by
  cases op <;> try contradiction
  all_goals
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,ran]

theorem runs {a : Activation} (ordinary : serial op)
    (atPC : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : runOp policy a.frame.slots w.memory op = .ok ⟨ok,slots,mem⟩) :
    ∃ banks, Scheduler.active p cfg policy a w = .ok
      (.active {a with frame := {a.frame with pc := if ok then y else n, slots}, banks},
       {w with memory := mem}) := by
  obtain ⟨banks,go⟩ := serial_run (p := p) (cfg := cfg) ordinary atPC ran
  exact ⟨banks,go _ _⟩

end Vive.Core.Reference.Interleaving.CallTree
