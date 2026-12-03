-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Selected
import ViveProofs.Concurrency.Bridge
import ViveProofs.Concurrency.Communication.Agreement
import Vive.Compiler.Optimization.Scheduled.Replay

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

private theorem finished (pick : Banks.scheduled p) :
    Runs p a args cfg policy mem out ↔ ∃ n o, Scheduler.execute p a args (grantsFor a) cfg policy n mem = .ok o ∧
      response a.decl.args.length (Banks.data o) = out := by
  constructor
  · rintro ⟨_,done,h⟩
    obtain ⟨n,o,ran,rfl⟩ := (schedule pick).mp done
    exact ⟨n,o,ran,h⟩
  · rintro ⟨n,o,ran,h⟩
    exact ⟨_,(schedule pick).mpr ⟨n,o,ran,rfl⟩,h⟩

private theorem Replayed.align (c : Replayed p q name) (typed : Inputs p.records c.workers.worker.before.decl args)
    (left : Scheduler.execute p c.workers.worker.before args (grantsFor c.workers.worker.before) cfg policy n mem = .ok first)
    (right : Scheduler.execute q c.workers.worker.after args (grantsFor c.workers.worker.after) cfg policy k mem = .ok second) :
    response c.workers.worker.before.decl.args.length (Banks.data first) = response c.workers.worker.after.decl.args.length (Banks.data second) := by
  obtain ⟨stop,held,rs,w,ran,rfl⟩ := Interleaving.Schedule.executed_iff.mp right
  obtain ⟨_,_,_,_,_,path,same,_⟩ := c.workers.transport typed ran
  have eq := c.source.observe c.workers.worker.source typed path left
  unfold Banks.data
  rw [←eq]
  exact congrArg (fun obs => (obs,w.memory)) same

/-- Finite schedules transport across the inlined region. The source
network has a unique observation at completion, so its stock order
returns the same data as the expanded order. -/
theorem Replayed.pair (c : Replayed p q name) : Pair p q c.workers.worker.before c.workers.worker.after := by
  intro args input cfg policy mem out
  have target : Inputs q.records c.workers.worker.after.decl args := by rw [←c.records]; exact input_frame c.workers.worker.body.layout.1 input
  rw [finished c.workers.original,finished c.workers.prepared]
  constructor
  · rintro ⟨n,src,done,eq⟩
    obtain ⟨res,ok⟩ := c.target.execute (cfg := cfg) (policy := policy) (mem := mem) c.workers.worker.target target
    exact ⟨_,res,ok,(c.align input done ok).symm.trans eq⟩
  · rintro ⟨n,res,ok,eq⟩
    obtain ⟨src,done⟩ := c.source.execute (cfg := cfg) (policy := policy) (mem := mem) c.workers.worker.source input
    exact ⟨_,src,done,(c.align input done ok).trans eq⟩

theorem Comparison.runWith (c : Comparison p q name) (options : c.arbitrary = true ∨ cfg = {})
    (input : Inputs p.records c.before.decl args) :
    Runs p c.before args cfg policy mem out ↔ Runs q c.after args cfg policy mem out := by
  cases c with
  | direct c => exact c.run input
  | replayed c => exact c.pair _ input _ _ _ _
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
    (source_ : gate p c.before.decl.name = .ok ()) (target_ : gate q c.after.decl.name = .ok ()) :
    Calls p c.before args policy mem out ↔ Calls q c.after args policy mem out := by
  rw [allowed source_,allowed target_]
  exact c.run input

/-- A successful preflight comparison covers both permitted calls and
the exact diagnostic returned by a denied call at any budget. -/
theorem Comparison.public (c : Comparison p q name) (gates : GateAgreement p q name)
    (input : Inputs p.records c.before.decl args) :
    Public (gate p name) (Calls p c.before args policy mem) obs ↔
      Public (gate q name) (Calls q c.after args policy mem) obs := by
  rw [public_call c.source,public_call c.target,gates.1,gates.2]
  cases obs with
  | denied => rfl
  | completed r => simp only [Public,c.run input]

end Vive.Compiler.Optimization.Selected
