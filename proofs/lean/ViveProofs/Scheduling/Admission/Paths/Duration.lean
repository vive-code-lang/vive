-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Completion
import ViveProofs.Scheduling.Admission.Paths.History

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Runtime.Service (RunOptions)
open Interleaving

namespace Certificate
variable (c : Certificate src compiled root target nominal) {d : Hosted.Driver σ}

abbrev run (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (host : σ) (xs : Actuals) (mem : Memory)
    (vote : Votes) (ticks : List Nat) :=
  Hosted.run d c.graph cfg policy (c.start xs mem).1 ((c.start xs mem).2,host) ticks vote

private theorem enough (done : ∀ vote, Stops (c.groups.run (c.projection.provider d) cfg policy host xs mem vote ticks)) :
    ∀ vote, Stops (c.run d cfg policy host xs mem vote ticks) := by
  intro vote
  obtain ⟨o,hs,bs,w,run⟩ := done (c.projection.choices vote)
  have actual := c.projection.erase c.located run
  refine ⟨o,hs,bs,w,?_⟩
  simp only [Certificate.run,start,c.initial]
  exact actual

private theorem necessary (fits : aligned c.worker xs) (fresh : ticks.Nodup)
    (all : ∀ vote, Stops (c.run d cfg policy host xs mem vote ticks)) :
    ∀ vote, Stops (c.groups.run (c.projection.provider d) cfg policy host xs mem vote ticks) := by
  intro vote
  obtain ⟨u,z,copy_⟩ := c.groups.ready (driver := c.projection.provider d) (cfg := cfg) (policy := policy) (mem := mem)
    (host := host) (ticks := ticks) (vote := vote) (c.fits.mp fits)
  obtain ⟨bits,done⟩ := c.projection.originalRun c.located fresh copy_
  obtain ⟨stop,hs,bs,w,run⟩ := all (fun i _ => bits i)
  simp only [Certificate.run,start,c.initial] at run
  have tree := (Prod.mk.inj (Except.ok.inj (done.symm.trans run))).1
  cases u <;> cases tree
  exact ⟨stop,hs,bs,z,copy_⟩

/-- At the deadline every schedule finishes under every voter.
    On any shorter schedule with distinct timestamps, a voter
    can keep a worker live by selecting the worst pattern. -/
structure Deadline (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (h : σ) (xs : Actuals) (m : Memory) (n : Nat) : Prop where
  sufficient : ∀ ticks, n ≤ ticks.length → ∀ vote, Stops (c.run d cfg policy h xs m vote ticks)
  necessary : ∀ ticks, ticks.Nodup → (∀ vote, Stops (c.run d cfg policy h xs m vote ticks)) → n ≤ ticks.length

theorem sharp (fits : aligned c.worker xs) (time : c.groups.Maximum cfg policy xs m n) : c.Deadline d cfg policy h xs m n where
  sufficient _ n := c.enough ((c.groups.sharp (c.fits.mp fits) time).mp n)
  necessary _ fresh all := (c.groups.sharp (c.fits.mp fits) time).mpr (c.necessary fits fresh all)

theorem Deadline.unique {c : Certificate src compiled root target nominal}
    (left : c.Deadline d cfg policy h xs m n) (right : c.Deadline d cfg policy h xs m k) : n = k := by
  have l := left.necessary (List.range k) List.nodup_range (right.sufficient (List.range k) (by simp))
  have r := right.necessary (List.range n) List.nodup_range (left.sufficient (List.range n) (by simp))
  simp only [List.length_range] at l r
  omega

/-- The source can enumerate all results at some finite depth
    exactly when the actual callable has a uniform deadline. -/
theorem total_iff (valid : c.assumptions xs m) :
    Complete src root policy xs m ↔ aligned c.worker xs ∧ ∃ n, c.Deadline d cfg policy h xs m n := by
  rw [c.complete_iff]
  constructor
  · intro completed
    have fits := c.fits.mpr completed.aligned
    obtain ⟨n,maximum_⟩ := c.groups.duration (cfg := cfg) valid completed
    exact ⟨fits,n,c.sharp fits maximum_⟩
  · rintro ⟨fit,n,bound⟩
    have done := bound.sufficient (List.range n) (by simp)
    exact c.groups.resolved (c.fits.mp fit) valid (c.necessary fit List.nodup_range done)

end Certificate

end ViveProofs.Scheduling.Admission.Paths
