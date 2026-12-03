-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Run
import Vive.Compiler.Correspondence.Tasks.History.Record

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference

open Interleaving
open Scheduler (Task)
open Vive.Compiler.Correspondence.Scheduling (driven turn)
open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp stamp)

def Members (p : Checked) (log : List Stamp) :=
  ∀ e ∈ log, ∀ a, e.before = .active a → a.frame.proc ∈ p.procs

private theorem before (loc : Located p s) (found : (stamp addr tick s u w v).before = .active a) : a.frame.proc ∈ p.procs := by
  induction loc generalizing addr tick u with
  | @active x valid =>
    cases u <;> cases found
    all_goals
      have h := valid.1
      rw [Fault.Member,Checked.findProc?_eq] at h
      exact List.mem_of_find?_eq_some h
  | done | fault => cases u <;> contradiction
  | @joining l r _ _ _ _ _ _ il ir =>
    cases u with
    | active | returned => contradiction
    | joining =>
      simp only [stamp] at found
      split at found <;> first | exact il found | exact ir found | contradiction

theorem members {d : Hosted.Driver σ} (loc : Located p t)
    (r : Recorded (driven d p cfg policy vote) Prod.fst t w ticks log u z) : Members p log := by
  induction r with
  | nil => simp [Members]
  | cons step _ ih =>
    intro e mem a hit
    rcases List.mem_cons.mp mem with rfl | more
    · exact before loc hit
    · exact ih (loc.next step) _ more _ hit

namespace Projection
variable (b : Projection copies original) {d : Hosted.Driver σ}

def mark (e : Stamp) := {e with before := b.task e.before,after := b.task e.after}

theorem stamped (s t : Task) :
    stamp path tick (b.task s) (b.task t) w v = b.mark (stamp path tick s t w v) := by
  induction s generalizing t path tick with
  | active | returned => cases t <;> rfl
  | joining a site cut l r il ir =>
    cases t with
    | active | returned => rfl
    | joining =>
      have route : turn tick (b.task l) (b.task r) = turn tick l r := by simp [turn]
      simp only [Relabel.task,stamp,route]
      cases turn tick l r <;> try rfl
      rename_i side
      cases side <;> first | exact il _ | exact ir _

/-- Restore the whole chronological log. Worker selections,
    placement in the tree and worlds on both sides of every
    action remain visible at the original instruction positions. -/
theorem recorded (here : Located copies t)
    (r : Recorded (driven (b.provider d) copies cfg policy (b.choices vote)) Prod.fst t w ticks stamps u z) :
    Recorded (driven d original cfg policy vote) Prod.fst (b.task t) w ticks (stamps.map b.mark) (b.task u) z := by
  induction r with
  | nil => exact .nil
  | @cons tick _ _ _ _ _ _ _ _ step tail ih =>
    obtain ⟨_,act⟩ := b.step here step
    simp only [List.map_cons,←stamped]
    exact .cons (act (vote tick) (fun _ _ => rfl)) (ih (here.next step))

end Projection

end ViveProofs.Scheduling.Copies
