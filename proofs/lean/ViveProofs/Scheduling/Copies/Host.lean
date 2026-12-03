-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Active
import ViveProofs.Scheduling.Admission.Host
import Vive.Compiler.Correspondence.Scheduling.Host

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

open Interleaving
open Vive.Compiler.Correspondence.Scheduling (advance_iff)
open Admission (gate mandatory)
namespace Projection
variable (b : Projection copies original) {d : Hosted.Driver σ}

/-- Invoke the original provider on its original declaration. -/
def provider (d : Hosted.Driver σ) : Hosted.Driver σ :=
  fun decl => d {decl with name := b.name decl.name}

private theorem delivered {a : Scheduler.Activation} (loc : a.frame.proc ∈ copies.procs)
    (h : Hosted.Activity (b.provider d) copies cfg policy a w z t v k) :
    Hosted.Activity d original cfg policy (b.leaf a) w z (b.task t) v k := by
  cases h with
  | ordinary ran => exact .ordinary (b.active loc ran)
  | waiting at_ prep found native send | returned at_ prep found native send =>
    have mapped := b.code _ loc a.frame.pc
    rw [at_] at mapped
    have target := b.resolves found
    unfold provider at send
    rw [←b.header] at send
    first
    | exact .waiting mapped prep target (by simpa [b.header] using native) send
    | exact .returned mapped prep target (by simpa [b.header] using native) send

private theorem gate_eq {a : Scheduler.Activation} (loc : a.frame.proc ∈ copies.procs) : gate (b.leaf a) = gate a := by
  unfold gate leaf frame
  dsimp only
  rw [b.code _ loc]
  cases a.frame.proc.code[a.frame.pc]? with
  | none => rfl
  | some ins =>
    cases ins <;> try rfl
    case step op y n => cases op <;> rfl

private theorem must (a : Scheduler.Activation) : mandatory (b.leaf a) = mandatory a := by
  simp only [mandatory,leaf,frame,b.header]

theorem select {a : Scheduler.Activation} (loc : a.frame.proc ∈ copies.procs)
    (same : f (b.leaf a) = g a)
    (run : Hosted.select (b.provider d) copies cfg policy g a s = .ok (t,v)) :
    Hosted.select d original cfg policy f (b.leaf a) s = .ok (b.task t,v) := by
  obtain ⟨w,h⟩ := s
  obtain ⟨v,k⟩ := v
  change (if gate a && !mandatory a && !g a then _ else _) = _ at run
  change (if gate (b.leaf a) && !mandatory (b.leaf a) && !f (b.leaf a) then _ else _) = _
  rw [b.gate_eq loc,b.must,same]
  split at run
  · rename_i deny
    rw [if_pos deny]
    cases got : Scheduler.active copies cfg {policy with admitParallel := false} a w with
    | error => rw [got] at run; contradiction
    | ok val =>
      obtain ⟨_,_⟩ := val
      rw [got] at run; cases run
      rw [b.active loc got];rfl
  · rename_i grant
    rw [if_neg grant]
    exact advance_iff.mpr (b.delivered loc (advance_iff.mp run))

end Projection

end ViveProofs.Scheduling.Copies
