-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement.Closure
import Vive.Core.Reference.Interleaving.Bridge

/-! # Agreement between finite worker schedules

    The budget guarantees the stock scheduler returns. The
    interaction checks cover every state in the worker network. -/
namespace Vive.Core.Reference.Interleaving.Agreement

open Waiting.Network (Budget)

structure Certificate (p : Checked) (name : String) where
  plan : Strong.Plan (Bridge.declarations p) p name
  budget : Budget plan.network
  orders : plan.network.states.all (compatible p) ∨
    Nonempty (Opening.CheckedSet p plan.scope.proc) ∧ plan.network.states.all (Closure.resolves p)

def certify (p : Checked) (name : String) : Result (Certificate p name) := do
  let c ← Strong.plan (Bridge.declarations p) p name
  let some budget := c.network.budget? | throw "the worker network has no finite completion budget"
  if basic : c.network.states.all (compatible p) then return ⟨c,budget,Or.inl basic⟩
  if off : c.network.states.all (Closure.resolves p) then
    let first ← Opening.verify c.network
    return ⟨c,budget,Or.inr ⟨⟨first⟩,off⟩⟩
  throw "unresolved concurrent instructions with channel I/O disabled"

theorem Strong.Plan.progress (c : Strong.Plan src p name) (typed : FrameOccupancy.Composition.Inputs p.records c.scope.proc.decl args) :
    Runnable.Progress p cfg policy c.scope.proc args mem Hosted.closed () (fun _ _ => true) := by
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := Hosted.closed) (names := c.scope.frame.names) c.closed
  exact Runnable.ordinary c.scope c.ready typed answers accepts

theorem Certificate.execute (c : Certificate p name) (found : p.findProc? name = some q)
    (typed : FrameOccupancy.Composition.Inputs p.records q.decl args) :
    ∃ out, Scheduler.execute p q args (Runnable.grants q) cfg policy c.budget.fuel mem = .ok out := by
  cases Option.some.inj (found.symm.trans c.plan.scope.resolved)
  exact c.budget.execute c.plan.ready (c.plan.progress typed) (Nat.le_refl _)

end Vive.Core.Reference.Interleaving.Agreement
