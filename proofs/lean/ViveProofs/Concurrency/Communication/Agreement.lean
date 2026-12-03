-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement
import ViveProofs.Concurrency.Communication

/-! # The observation of a terminating communicating schedule

    The network reader supplies enough stock fuel and identifies
    the same terminal state for every completing list of turns. -/
namespace Vive.Core.Reference.Interleaving.Agreement

open Waiting.Network (Budget)
open ViveProofs.Concurrency
open Scheduler (Task)

theorem Certificate.unique (c : Certificate p name) (found : p.findProc? name = some q)
    (typed : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (first : Schedule.run p cfg policy (Runnable.boot q args mem).1 (Runnable.boot q args mem).2 xs = .ok (.returned stop h b,w))
    (second : Schedule.run p cfg policy (Runnable.boot q args mem).1 (Runnable.boot q args mem).2 ys = .ok (.returned s hs bs,z)) :
    (Task.returned stop h b,w) = (.returned s hs bs,z) := by
  cases Option.some.inj (found.symm.trans c.plan.scope.resolved)
  let proof : ViveProofs.Concurrency.Communication.Certificate _ p name := ⟨c.plan,c.squares⟩
  exact ((ViveProofs.Concurrency.Communication.Certificate.connection proof typed).unique second first).2

theorem Certificate.observe (c : Certificate p name) (found : p.findProc? name = some q)
    (typed : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (first : Schedule.run p cfg policy (Runnable.boot q args mem).1 (Runnable.boot q args mem).2 xs = .ok (.returned stop h b,w))
    (stock : Scheduler.execute p q args (Runnable.grants q) cfg policy fuel mem = .ok out) :
    (stop,w.memory) = (out.stop,out.memory) := by
  obtain ⟨_,_,_,_,second,rfl⟩ := Schedule.executed_iff.mp stock
  cases c.unique found typed first second
  rfl

end Vive.Core.Reference.Interleaving.Agreement
