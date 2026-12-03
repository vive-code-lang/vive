-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Frames
import Vive.Core.Reference.InstructionStep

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
  simp only [ordinary,at_] at h
  unfold ordinaryOp
  split <;> first | rfl | contradiction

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

private theorem rejected (r : routes rank q pc ins watch) (h : Scheduler.allocation? q.decl ins = some (i,n,next_)) :
    within rank q n (level rank q pc) := by
  unfold Scheduler.allocation? at h
  split at h <;> try contradiction
  all_goals first | (cases h; exact (r.1 rfl).2) | (split at h <;> cases h; exact (r.1 rfl).2)

set_option maxHeartbeats 1000000 in
theorem advanceFrame {a : Activation} (cur : Focus plan a.frame a.stack limit)
    (off : ordinary a.frame) (run : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Bounded plan limit t := by
  unfold Scheduler.advanceFrame at run
  dsimp only at run
  cases alloc : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [alloc] at run
  case' some triple =>
    obtain ⟨slot,no,acquire⟩ := triple
    split at run
    · cases run
      exact .active (Cursor.go cur (rejected (plan.rule cur.mem (Cursor.fetched cur)) alloc))
  all_goals
    obtain ⟨_,_,move⟩ := Result.bind_ok run
    obtain ⟨out,step,post⟩ := Result.bind_ok move
    have valid := follow cur off (InstructionStep.observed step)
    cases out with
    | stop => cases post; exact .done
    | next =>
      dsimp only at post
      repeat' first | contradiction | (cases post; exact .active valid) |
        (obtain ⟨_,_,post⟩ := Result.bind_ok post) | split at post

end ViveProofs.Scheduling.Admission.Order
