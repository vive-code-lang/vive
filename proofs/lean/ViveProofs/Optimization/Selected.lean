-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Selected
import ViveProofs.Concurrency.Bridge

/-! Compare completed observations from the engines used on each
side of the optimizer. A bridge on the target graph can establish
the default-options case when the first bank allocation is fresh. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference
open FrameOccupancy.Composition (Inputs)
open Banks (grantsFor)
variable {p q : Checked} {args : Slots} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {mem : Memory}

private theorem mapped_steps :
    Banks.Completes p a args (grantsFor a) cfg policy mem Banks.data out ↔
      ∃ fuel, (Scheduler.execute p a args (grantsFor a) cfg policy fuel mem).map Banks.data = .ok out := by
  constructor
  · rintro ⟨n,_,ran,rfl⟩; exact ⟨n,by rw [ran]; rfl⟩
  · rintro ⟨n,ran⟩
    cases step : Scheduler.execute p a args (grantsFor a) cfg policy n mem <;>
      simp only [step,Except.map] at ran <;> cases ran
    exact ⟨n,_,step,rfl⟩

theorem Comparison.runWith (c : Comparison p q name) (options : c.arbitrary = true ∨ cfg = {})
    (input : Inputs p.records c.before.decl args) :
    Runs p c.before args cfg policy mem out ↔ Runs q c.after args cfg policy mem out := by
  cases c with
  | direct c => exact c.run input
  | switched c =>
    let a := c.pair.before
    let b := c.pair.after
    have layout := c.pair.accepted.layout
    have typed : Inputs q.records b.decl args := by rw [←c.records]; exact input_frame layout input
    have init : grantsFor a = grantsFor b := by simp only [grantsFor,a,b,layout.2.2.2.1]
    have both (v) : Reached (dispatch p a args cfg policy mem) v ↔ Reached (dispatch q b args cfg policy mem) v := by
      rw [schedule c.before,Banks.complete_data c.pair input.arity,init,mapped_steps]
      simp only [Reached,plain c.after]
      cases v
      exact (c.serial.runWith options c.pair.target typed).symm
    change Runs p a args cfg policy mem out ↔ Runs q b args cfg policy mem out
    have arity : a.decl.args.length = b.decl.args.length := layout.1
    simp only [Runs,Gives,both,arity]

theorem Comparison.run (c : Comparison p q name) (input : Inputs p.records c.before.decl args) :
    Runs p c.before args {} policy mem out ↔ Runs q c.after args {} policy mem out :=
  c.runWith (.inr rfl) input

theorem Comparison.callable (c : Comparison p q name) (input : Inputs p.records c.before.decl args)
    (source_ : gate p = .ok ()) (target_ : gate q = .ok ()) :
    Calls p c.before args policy mem out ↔ Calls q c.after args policy mem out := by
  rw [allowed source_,allowed target_]
  exact c.run input

end Vive.Compiler.Optimization.Selected
