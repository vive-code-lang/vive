-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Timing

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
open Vive.Runtime.Service (RunOptions)
open Interleaving

private def latest (times : List (Option Nat)) := if times.all Option.isSome then (times.filterMap id).max? else none

private theorem latest_iff {α : Type} (items : List α) (f : α → Option Nat) :
    latest (items.map f) = some n ↔ (∃ x ∈ items, f x = some n) ∧ ∀ x ∈ items, ∃ k ≤ n, f x = some k := by
  have success : (items.map f).all Option.isSome ↔ ∀ x ∈ items, (f x).isSome := by simp
  have found (m) : m ∈ (items.map f).filterMap id ↔ ∃ x ∈ items, f x = some m := by simp
  constructor
  · intro max_
    unfold latest at max_
    split at max_ <;> try contradiction
    rename_i all
    obtain ⟨mem,le⟩ := List.max?_eq_some_iff'.mp max_
    refine ⟨(found _).mp mem,?_⟩
    intro x hit
    obtain ⟨k,ok⟩ := Option.isSome_iff_exists.mp (success.mp all x hit)
    exact ⟨k,le _ ((found _).mpr ⟨x,hit,ok⟩),ok⟩
  · rintro ⟨one,all⟩
    have done := success.mpr (fun x hit => by
      obtain ⟨k,_,eq⟩ := all x hit
      simp [eq])
    simp only [latest,done,↓reduceIte,List.max?_eq_some_iff']
    refine ⟨(found _).mpr one,fun k member => ?_⟩
    obtain ⟨x,h,eq⟩ := (found _).mp member
    obtain ⟨j,le,yes⟩ := all x h
    cases eq.symm.trans yes
    exact le

namespace Catalog
variable (c : Catalog src compiled root target nominal)

/-- Probe one order of turns for the ordinary launch and each
    possible first denial. The maximum is the precise number of
    turns sufficient for all host decisions and interleavings. -/
def horizon (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (ticks : List Nat) :=
  latest (c.choices.map (c.clock cfg policy xs mem ticks))

theorem horizon_iff (args : aligned c.worker xs) (ok : c.assumptions xs mem) :
    c.horizon cfg policy xs mem ticks = some n ↔ c.Maximum cfg policy xs mem n ∧ n ≤ ticks.length := by
  rw [horizon,latest_iff]
  constructor
  · rintro ⟨⟨i,hit,clk⟩,all⟩
    obtain ⟨time,le⟩ := (c.clock_iff hit args ok).mp clk
    refine ⟨⟨⟨i,hit,time⟩,?_⟩,le⟩
    intro x mem_
    obtain ⟨t,bound,read⟩ := all x mem_
    exact ⟨t,bound,(c.clock_iff mem_ args ok).mp read |>.1⟩
  · rintro ⟨⟨⟨i,hit,time⟩,all⟩,size⟩
    refine ⟨⟨i,hit,(c.clock_iff hit args ok).mpr ⟨time,size⟩⟩,?_⟩
    intro x member
    obtain ⟨t,bound,span⟩ := all x member
    exact ⟨t,bound,(c.clock_iff member args ok).mpr ⟨span,Nat.le_trans bound size⟩⟩

variable {driver : Hosted.Driver σ}

theorem measured (args : aligned c.worker xs) (ok : c.assumptions xs mem)
    (sample : c.horizon cfg policy xs mem probe = some n) :
    ∀ ticks : List Nat, n ≤ ticks.length ↔ ∀ vote, Stops (c.run driver cfg policy host xs mem vote ticks) :=
  c.sharp args ((c.horizon_iff args ok).mp sample).1

end Catalog

end ViveProofs.Scheduling.Admission
