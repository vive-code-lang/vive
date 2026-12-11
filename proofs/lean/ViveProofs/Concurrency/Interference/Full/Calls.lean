-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallStep
import ViveProofs.Concurrency.Interference.Full.Local
import Vive.Core.Reference.Interleaving.Bridge.Arms

/-! A callee without local slots needs no new private bank names.
    Each caller's actual bank rows and grant partition therefore
    suffice to fix the entire next task. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference
open Scheduler (Activation)
open Confluence (thread)

private theorem call {a : Activation}
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name types xs []) y n))
    (found : Machine.findProc p name = .ok q) (empty : q.decl.locals = []) : Free (Scheduler.active p cfg policy) a := by
  intro w u z ran other
  simp only [Scheduler.active,Interleaving.hit site] at ran ⊢
  cases Interleaving.frame_call site ran with
  | refused prep => exact Interleaving.CallStep.runs site (.refused prep)
  | entered prep lookup plain parts =>
    cases lookup.symm.trans found
    rw [Interleaving.CallStep.runs site (.entered prep found plain parts)]
    simp [Scheduler.privateBanks,empty]

abbrev isolated := Vive.Core.Reference.Interleaving.Bridge.Arms.isolated

theorem isolated.free {a : Activation} (ok : accepts (thread a) (fun _ => isolated p)) : Free (Scheduler.active p cfg policy) a := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,thread,pc,Option.any] at ok
  · contradiction
  unfold isolated Vive.Core.Reference.Interleaving.Bridge.Arms.isolated at ok
  split at ok
  · rename_i name _ _ _ _
    cases found : Machine.findProc p name <;> simp only [found,Except.toOption,Option.any] at ok
    · contradiction
    exact call pc found (List.isEmpty_iff.mp ok)
  · apply Full.free
    simpa [accepts,thread,pc] using ok

end ViveProofs.Concurrency.Interference.Full
