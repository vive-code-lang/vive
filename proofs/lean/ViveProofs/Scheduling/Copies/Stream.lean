-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Run
import ViveProofs.Scheduling.Admission.Infinite

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference

open Interleaving
open Scheduler (World Task Activation)
open Vive.Compiler.Correspondence.Scheduling (phase driven Diverges)
open Vive.Runtime.Service (RunOptions)
open Admission (Endless Votes)
variable {d : Hosted.Driver σ}

/-- An infinite sequence of live states on consecutive turns. -/
def Stream (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (vote : Votes) (s : Task × World × σ) :=
  ∃ run : Nat → Task × World × σ, run 0 = s ∧ ∀ i, phase (run i).1 = .live ∧
    Hosted.step d p cfg policy i (run i).2 (run i).1 (vote i) = .ok (run (i+1))

theorem Stream.infinite (run : Stream d p cfg policy vote s) : Diverges (driven d p cfg policy vote) s := by
  obtain ⟨t,init,move⟩ := run
  exact ⟨t,init,fun i => ⟨(move i).1,i,(move i).2⟩⟩

theorem stream (h : Endless d p cfg policy vote s) : Stream d p cfg policy vote s := by
  let S := {t // Endless d p cfg policy vote t}
  let more (i : Nat) (q : S) := q.property.next i
  let next (i : Nat) (q : S) : S := ⟨(more i q).choose,(more i q).choose_spec.2⟩
  let path : Nat → S := Nat.rec ⟨s,h⟩ next
  exact ⟨fun i => (path i).val,rfl,fun i => ⟨(path i).property.live,(more i (path i)).choose_spec.1⟩⟩

namespace Projection
variable (b : Projection copies original)

/-- Each turn has its own timestamp. A single voter on those
    timestamps realizes the entire infinite stream of decisions. -/
theorem unending (loc : Located copies s.1) (r : Stream (b.provider d) copies cfg policy f s) :
    ∃ bits : Nat → Bool, Stream d original cfg policy (fun i _ => bits i) (b.pair s) := by
  obtain ⟨path,init,step⟩ := r
  have member (i) : Located copies (path i).1 := by
    induction i with
    | zero => rwa [init]
    | succ i ih => exact ih.next (step i).2
  have pick (i) : ∃ bit, Hosted.step d original cfg policy i (path i).2 (b.task (path i).1) (fun _ => bit) =
      .ok (b.pair (path (i+1))) := by
    obtain ⟨leaf,advance⟩ := b.step (member i) (step i).2
    exact ⟨leaf.any (f i),advance _ (by intro _ eq; simp [eq])⟩
  refine ⟨fun i => (pick i).choose,fun i => b.pair (path i),congrArg b.pair init,fun i => ?_⟩
  exact ⟨(b.phase_eq _).trans (step i).1,(pick i).choose_spec⟩

end Projection

end ViveProofs.Scheduling.Copies
