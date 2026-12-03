-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement
import ViveProofs.Concurrency.Communication.Opening
import ViveProofs.Concurrency.Communication.Closure

/-! # The observation of a terminating communicating schedule

    The network reader supplies enough stock fuel and identifies
    the same terminal state for every completing list of turns. -/
namespace Vive.Core.Reference.Interleaving.Agreement

open Waiting.Network (Budget)
open ViveProofs.Concurrency
open Scheduler (Task)

theorem Certificate.balanced (c : Certificate p name) (typed : FrameOccupancy.Composition.Inputs p.records c.plan.scope.proc.decl args) :
    Communication.Balanced (Communication.Edge (Interference.Source.entry p cfg policy c.plan.scope.proc args m)) := by
  intro x y z l r
  rcases c.orders with plain | ⟨⟨early⟩,late⟩
  · let cert : Communication.Certificate _ _ _ := ⟨c.plan,plain⟩
    exact Communication.Balanced.ofDiamond (cert.connection typed).diamond l r
  cases io : cfg.channelIO
  · exact Communication.Closure.balanced c.plan late io typed l r
  · exact Communication.Balanced.ofDiamond (Communication.Opening.connection c.plan early io typed).diamond l r

theorem Certificate.terminal (c : Certificate p name) (typed : FrameOccupancy.Composition.Inputs p.records c.plan.scope.proc.decl args)
    (first : (Interference.Source.entry p cfg policy c.plan.scope.proc args m).run xs = .ok (.returned stop h b,w))
    (second : (Interference.Source.entry p cfg policy c.plan.scope.proc args m).run ys = .ok (.returned s hs bs,z)) :
    Communication.count (Interference.Source.entry p cfg policy c.plan.scope.proc args m) xs =
        Communication.count (Interference.Source.entry p cfg policy c.plan.scope.proc args m) ys ∧
      (Task.returned stop h b,w) = (.returned s hs bs,z) := by
  have permit : Communication.Permission (Interference.Source.entry p cfg policy c.plan.scope.proc args m) :=
    fun seen => (Communication.Plan.snapshot c.plan typed seen).authority
  obtain ⟨_,len,more⟩ := Communication.Balanced.remaining (c.balanced typed) (permit.path first) Communication.terminal (permit.path second)
  obtain ⟨rfl,same⟩ := more.terminal Communication.terminal
  exact ⟨len,same.symm⟩

theorem Certificate.unique (c : Certificate p name) (found : p.findProc? name = some q)
    (typed : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (first : Schedule.run p cfg policy (Runnable.boot q args mem).1 (Runnable.boot q args mem).2 xs = .ok (.returned stop h b,w))
    (second : Schedule.run p cfg policy (Runnable.boot q args mem).1 (Runnable.boot q args mem).2 ys = .ok (.returned s hs bs,z)) :
    (Task.returned stop h b,w) = (.returned s hs bs,z) := by
  cases Option.some.inj (found.symm.trans c.plan.scope.resolved)
  exact (c.terminal typed first second).2

theorem Certificate.observe (c : Certificate p name) (found : p.findProc? name = some q)
    (typed : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (first : Schedule.run p cfg policy (Runnable.boot q args mem).1 (Runnable.boot q args mem).2 xs = .ok (.returned stop h b,w))
    (stock : Scheduler.execute p q args (Runnable.grants q) cfg policy fuel mem = .ok out) :
    (stop,w.memory) = (out.stop,out.memory) := by
  obtain ⟨_,_,_,_,second,rfl⟩ := Schedule.executed_iff.mp stock
  cases c.unique found typed first second
  rfl

theorem Certificate.completed (c : Certificate p name) (typed : FrameOccupancy.Composition.Inputs p.records c.plan.scope.proc.decl args)
    (first : (Interference.Source.entry p cfg policy c.plan.scope.proc args m).run xs = .ok (.returned stop h b,w)) :
    (Interference.Source.entry p cfg policy c.plan.scope.proc args m).run ys = .ok (.returned stop h b,w) ↔
      Communication.count (Interference.Source.entry p cfg policy c.plan.scope.proc args m) ys =
        Communication.count (Interference.Source.entry p cfg policy c.plan.scope.proc args m) xs := by
  constructor
  · intro run; exact (c.terminal typed run first).1
  · intro len
    have permit : Communication.Permission (Interference.Source.entry p cfg policy c.plan.scope.proc args m) :=
      fun seen => (Communication.Plan.snapshot c.plan typed seen).authority
    obtain ⟨_,_,ran⟩ := (c.plan.progress (cfg := cfg) (policy := policy) (mem := m) typed).stock ys
    obtain ⟨n,size,more⟩ := Communication.Balanced.remaining (c.balanced typed) (permit.path first) Communication.terminal (permit.path ran)
    have zero : n = 0 := by omega
    cases zero
    rw [more.zero] at ran
    exact ran

theorem Certificate.converges (c : Certificate p name) (found : p.findProc? name = some q)
    (typed : FrameOccupancy.Composition.Inputs p.records q.decl args) :
    Communication.Converges (Interference.Source.entry p cfg policy q args mem) c.budget.fuel := by
  cases Option.some.inj (found.symm.trans c.plan.scope.resolved)
  have ready := c.plan.progress (cfg := cfg) (policy := policy) (mem := mem) typed
  obtain ⟨_,out⟩ := c.budget.execute c.plan.ready ready (Nat.le_refl _)
  obtain ⟨stop,held,banks,w,stock,_⟩ := Schedule.executed_iff.mp out
  refine ⟨stop,held,banks,w,stock,?_,fun _ => c.completed typed stock,fun _ _ _ _ _ run => (c.terminal typed run stock).2⟩
  intro choice fair
  obtain ⟨n,_,_,_,_,ran⟩ := c.budget.fair c.plan.ready ready fair
  refine ⟨n,?_⟩
  rw [(c.terminal typed ran stock).2] at ran
  exact ran

end Vive.Core.Reference.Interleaving.Agreement
