-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Residency.Machine
import ViveProofs.Scheduling.Relabel.Frame
import Vive.Core.Reference.Interleaving.ActiveStep

namespace ViveProofs.Concurrency.Interference.Residency
open Vive.Core Reference

open Scheduler (Task Activation World)
open Interleaving (hit)
open Confluence (thread accepts)
variable {a : Activation}

open Scheduling.Relabel (identity identity_stack identity_leaf identity_task)

private theorem frame (pc : a.frame.proc.code[a.frame.pc]? = some ins) (ok : bounded ins)
    (ordinary : basic a.frame.proc.decl ins) (simple : direct ins)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) :
    Scheduler.advanceFrame p cfg policy a (world w) = .ok (t,world v) := by
  have no : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = none := by
    rw [hit pc]
    exact (normal (p := p) (cfg := cfg) (policy := policy) (w := w) pc ordinary).2
  obtain ⟨u,move,_⟩ := Confluence.framed no ran
  have replay : Machine.advance p policy (identity.frame a.frame) (identity.stack a.stack) (fill w.memory) =
      (Machine.advance p policy a.frame a.stack w.memory).map (identity.nextWith fill) := by
    rw [identity_stack,show identity.frame a.frame = a.frame from rfl,machine pc ok simple move,move]
    cases u <;> simp only [Except.map,Scheduling.Relabel.nextWith,identity_stack] <;> rfl
  have same := identity.advanceMap (cfg := cfg) fill id (Scheduling.Copies.redirect_id _).symm replay
  simpa only [identity_leaf,identity_task,ran,Except.map,world,id_eq] using same

theorem active (ok : accepts (thread a) (fun _ => bounded)) (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Scheduler.active p cfg policy a (world w) = .ok (t,world v) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,thread,pc,Option.any] at ok
  · contradiction
  rename_i ins
  have normalized := bounded.supported (d := a.frame.proc.decl) ok
  cases Interleaving.active_step ran with
  | bank gate _ | protocol gate _ =>
    cases (hit pc).symm.trans gate
    contradiction
  | choice gate => simp only [Scheduler.active,gate]; rfl
  | fork gate launch =>
    cases launch with
    | denied off => exact Interleaving.LaunchStep.runs gate (.denied off)
    | started on site left right grants => exact Interleaving.LaunchStep.runs gate (.started on site left right grants)
  | frame step plain =>
    rw [Interleaving.active_plain plain]
    rw [hit pc] at plain
    have valid : basic a.frame.proc.decl ins ∧ direct ins := by
      cases ins <;> try exact ⟨normalized,rfl⟩
      case step op _ _ => cases op <;> first | contradiction | exact ⟨normalized,rfl⟩
    exact frame pc ok valid.1 valid.2 step

end ViveProofs.Concurrency.Interference.Residency
