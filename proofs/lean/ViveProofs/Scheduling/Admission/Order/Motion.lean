-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Frames
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Scheduler.FrameStep

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Machine (Next)
open Scheduler (Activation)
variable {plan : Plan p watch}

def movement (plan : Plan p watch) (limit : Nat) : Next → Prop
  | .next f ks _ => Focus plan f ks limit
  | .stop .. => True

private theorem resolved (h : p.procs.find? (·.decl.name == name) = some q) : Machine.findProc p name = .ok q := by
  simp [Machine.findProc,h]

def ordinary (f : Machine.Frame) := !(f.proc.code[f.pc]? matches some (.step .joinStart ..))

private theorem operation {f : Machine.Frame} (h : ordinary f) (at_ : f.proc.code[f.pc]? = some (.step op y n)) : ordinaryOp op := by
  unfold ordinary at h
  rw [at_] at h
  cases op <;> first | rfl | contradiction

theorem follow (focus : Focus plan f ks limit) (other : ordinary f) (step : InstructionStep p policy f ks m out) : movement plan limit out := by
  cases step with
  | fault => trivial
  | jump site => exact Cursor.go focus (plan.rule focus.mem site)
  | ret site =>
    cases ks with
    | nil => trivial
    | cons => exact Cursor.resume focus _
  | op site _ =>
    have r := plan.rule focus.mem site
    obtain ⟨yes,no⟩ := r.1 (operation other site)
    exact Cursor.choose focus yes no _
  | refused site _ => exact Cursor.go focus ((plan.rule focus.mem site).1 rfl).2
  | call site prep found _ =>
    have r := plan.rule focus.mem site
    exact Cursor.invoke (k := ⟨_,_,_,_,_⟩) focus rfl ⟨(r.1 rfl).1,(r.1 rfl).2,r.2⟩ (resolved found)

theorem Cursor.fetched (cur : Cursor plan q pc ks limit) : q.code[pc]? = some q.code[pc]! := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cur.live]

theorem advanceFrame {a : Activation} (cur : Focus plan a.frame a.stack limit)
    (off : ordinary a.frame) (run : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Bounded plan limit t := by
  cases v
  cases Scheduler.frame_step run with
  | denied get _ =>
    obtain ⟨_,_,site,_⟩ := Scheduler.allocation_refusal get
    have hit := (Cursor.fetched cur).trans (congrArg some site)
    exact .active (Cursor.go cur ((plan.rule cur.mem hit).1 (operation off hit)).2)
  | stop _ => exact .done
  | next move => exact .active (follow cur off (InstructionStep.observed move))

end ViveProofs.Scheduling.Admission.Order
