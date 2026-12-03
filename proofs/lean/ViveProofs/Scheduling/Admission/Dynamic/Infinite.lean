-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Ready
import ViveProofs.Scheduling.Admission.Dynamic.Offsets
import Vive.Compiler.Correspondence.Scheduling.Infinite

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Scheduling (phase driven Continues Diverges)

abbrev Trace (σ : Type) := Nat → Task × World × σ

/-- A single infinite chronological history with a stream of
    decisions indexed by conditional launches. -/
def Plays (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy)
    (path : Trace σ) (stream : Nat → Bits) := ∀ i, phase (path i).1 = .live ∧ ∃ tick,
      take d p cfg policy tick (path i).2 (path i).1 (stream i) = .ok (path (i+1)) ∧
      stream (i+1) = (stream i).next (asked tick (path i).1)

theorem plays {path : Trace σ} (valid : ∀ i, Continues (driven d p cfg policy vote) (path i) (path (i+1))) :
    ∃ stream, Plays d p cfg policy path stream := by
  let tick := fun i => (valid i).2.choose
  let ask := fun i => asked (tick i) (path i).1
  let answer := fun i => (pick (tick i) (path i).1).any (vote (tick i))
  obtain ⟨stream,data⟩ := Bits.schedule ask answer
  refine ⟨stream,fun i => ⟨(valid i).1,tick i,?_,(data i).2⟩⟩
  apply (select_iff ?_).trans (show Hosted.step d p cfg policy (tick i) (path i).2 (path i).1 (vote (tick i)) = _ from (valid i).2.choose_spec)
  intro a hit conditional
  have pos : ask i := by simp [ask,asked,hit,conditional]
  simpa [answer,hit] using (data i).1 pos

private theorem freshOrder (tasks : Nat → Task) (ticks : Nat → Nat) :
    ∃ order : Nat → Nat, (∀ i, order i < order (i+1)) ∧ ∀ i, Route (ticks i) (order i) (tasks i) := by
  let next := fun i k => Route.fresh (tasks (i+1)) (ticks (i+1)) (k+1)
  let schedule : Nat → Nat := Nat.rec (ticks 0) (fun i k => (next i k).choose)
  refine ⟨schedule,fun i => (next i (schedule i)).choose_spec.1,?_⟩
  intro i
  cases i with
  | zero => exact Route.self ..
  | succ i => exact (next i (schedule i)).choose_spec.2

/-- One increasing sequence of timestamps and one fixed voter
    reproduce every state of an infinite stream execution. -/
theorem Plays.restore (valid : Plays d p cfg policy path stream) :
    ∃ (order : Nat → Nat) (vote : Bits), (∀ i, order i < order (i+1)) ∧
      ∀ i, Hosted.step d p cfg policy (order i) (path i).2 (path i).1 (timed vote (order i)) = .ok (path (i+1)) := by
  let tick := fun i => (valid i).2.choose
  obtain ⟨order,inc,route⟩ := freshOrder (fun i => (path i).1) tick
  obtain ⟨vote,chosen⟩ := assign (slot := order) (need := fun _ => true)
    (injective (need := fun _ => true) (fun i => Nat.le_of_lt (inc i)) (fun i _ => inc i)) (fun i => stream i 0)
  refine ⟨order,vote,inc,fun i => ?_⟩
  have same_ : timed vote (order i) = fun _ => stream i 0 := funext fun _ => chosen i rfl
  rw [same_]
  exact ((route i).visit (f := Hosted.select d p cfg policy (fun _ => stream i 0)) (fun _ _ => rfl)).symm.trans
    (valid i).2.choose_spec.1

def Endless (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (s : Task × World × σ) (b : Bits) :=
  ∃ path stream, path 0 = s ∧ stream 0 = b ∧ Plays d p cfg policy path stream

theorem diverges_iff :
    (∃ vote, Diverges (driven d p cfg policy vote) s) ↔ ∃ bits, Endless d p cfg policy s bits := by
  constructor
  · rintro ⟨_,path,initial_,step⟩
    obtain ⟨stream,ok⟩ := plays step
    exact ⟨_,path,stream,initial_,rfl,ok⟩
  · rintro ⟨_,path,_,initial_,_,valid⟩
    obtain ⟨order,vote,_,step⟩ := valid.restore
    exact ⟨timed vote,path,initial_,fun i => ⟨(valid i).1,order i,step i⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic
