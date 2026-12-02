-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Closed
import Vive.Core.Reference.FrameOccupancy.Lifetime

namespace Vive.Core.Reference.Interleaving.Hosted
open Ownership (Appends Valid)

private theorem Clears.receipts (sweep : Clears s m t n) : Appends m n := by
  induction sweep with
  | done => exact .same rfl rfl
  | vacant _ _ ih => exact ih
  | @release _ _ item _ _ _ _ _ ih =>
    obtain ⟨_,record⟩ := Destruction.inventory_exists item
    rw [Destruction.release_inventory record] at ih
    exact (Appends.dispose ..).trans ih

private theorem Action.receipts (a : Action p policy m t u n) : Appends m n := by
  cases a with
  | same | denied | launch | joined => exact .same rfl rfl
  | stop step | advance step => exact Ownership.advance_receipts step
  | scheduled _ _ update _ =>
    cases update with
    | same => exact .same rfl rfl
    | cleanup sweep => exact sweep.receipts

private theorem edits (h : Provider.Edits d args m n) : Appends m n := by
  induction h with
  | empty => exact .same rfl rfl
  | field _ _ _ _ ih => exact ih

theorem Event.receipts (step : Event driver p cfg policy t w host u v next) : Appends w.memory v.memory := by
  induction step with
  | ordinary _ a => exact a.receipts
  | wait => exact .same rfl rfl
  | call h => exact edits h.contract.edits
  | left _ ih | right _ ih => exact ih

theorem Trace.receipts (trace : Trace driver p cfg policy t w host u v next) : Appends w.memory v.memory := by
  induction trace with
  | empty => exact .same rfl rfl
  | step e _ ih => exact e.receipts.trans ih

/-- A worker cannot reuse an identity that has been released. The initial
    account includes any resources belonging to the host. -/
theorem lifetime {c : Certificate source p name} {w : Scheduler.World}
    (typed : FrameOccupancy.Composition.Inputs p.records c.proc.decl args)
    (answers : Respondent p c.frame.names driver) (transfers : Accounted driver p bank)
    (valid : Valid w.memory (fun a => a.frame args + bank host a))
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Valid v.memory (total bank t next) ∧ Appends w.memory v.memory :=
  ⟨(balanced typed answers transfers valid.capacity ran).valid valid, (prefixes typed answers ran).2.receipts⟩

end Vive.Core.Reference.Interleaving.Hosted

