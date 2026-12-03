-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Results
import ViveProofs.Scheduling.Admission.Total

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Tasks.History (hosted_log)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Runtime.Service (RunOptions)

variable {α : Type} [Origin α] {src : Result α}

namespace Catalog
variable (c : Catalog src compiled root target nominal selection) {d : Hosted.Driver σ}

abbrev run (driver : Hosted.Driver σ) := hosted c.original driver

abbrev allMasks := subsets c.jobs

/-- Every lexical choice of which named launches to decline
    yields a finite answer. -/
def Total (policy : RunPolicy) (xs : Actuals) (m : Memory) :=
  ∀ j ∈ c.allMasks, Terminates src root policy (keys j) xs m

theorem Total.aligned {c : Catalog src compiled root target nominal selection} (h : c.Total policy xs m) :
    aligned c.worker xs := by
  obtain ⟨_,_,_,found,ran⟩ := h [] ((sublist c.jobs).mpr (List.nil_sublist _))
  rw [c.original.original] at found
  cases found
  exact Lexical.alignment c.original.lexical ran

/-- On any finite sequence of turns, all dynamic decisions
    complete exactly when all the checked static masks do. -/
theorem stopped (fit : aligned c.worker xs) :
    (∀ vote, Stops (c.run d cfg policy host xs mem vote ticks)) ↔
      ∀ j ∈ c.allMasks, Stops (trial c.original (mask j) cfg policy xs mem ticks) := by
  constructor
  · intro every j _
    exact (trial_iff (c := c.original) c.closed).mpr (every _)
  · intro all vote
    obtain ⟨t,⟨w,k⟩,done⟩ := c.ready (driver := d) (cfg := cfg) (policy := policy) (mem := mem)
      (host := host) (ticks := ticks) (vote := vote) fit
    obtain ⟨log,record⟩ := hosted_log done
    obtain ⟨same,_⟩ := Mask.replay c.closed record (c.matched record)
    obtain ⟨stop,held,banks,_,expected⟩ := all (chosen c.jobs log) (selected _)
    have end_ := Mask.unmapped (Prod.mk.inj (Except.ok.inj (same.symm.trans expected))).1
    exact ⟨stop,held,banks,(w,k),end_ ▸ done⟩

/-- Completing every admission on one schedule suffices to
    establish termination of all lexical patterns. -/
theorem resolved (inputs : aligned c.worker xs) (valid : c.assumptions xs m)
    (all : ∀ vote, Stops (c.run d cfg policy host xs m vote ticks)) : c.Total policy xs m := by
  intro j h
  exact Instance.resolves (c.cases j h) inputs (valid j h) (all _)

abbrev time (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (j : Jobs) :=
  Duration c.original (mask j) cfg policy xs mem

def Maximum (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (n : Nat) :=
  (∃ j ∈ c.allMasks, c.time cfg policy xs mem j n) ∧ ∀ j ∈ c.allMasks, ∃ k ≤ n, c.time cfg policy xs mem j k

theorem duration (valid : c.assumptions xs mem) (all : c.Total policy xs mem) :
    ∃ n, c.Maximum cfg policy xs mem n := by
  have h : [] ∈ c.allMasks := (sublist _).mpr (List.nil_sublist _)
  exact maximum c.allMasks (List.ne_nil_of_mem h) (fun j hit => Instance.turns (c.cases j hit) (valid j hit) (all j hit))

theorem sharp (fit : aligned c.worker xs) (max_ : c.Maximum cfg policy xs mem n) :
    n ≤ ticks.length ↔ ∀ vote, Stops (c.run d cfg policy host xs mem vote ticks) := by
  rw [stopped c fit]
  constructor
  · intro enough j hit
    obtain ⟨_,le,time⟩ := max_.2 j hit
    exact (time ticks).mpr (Nat.le_trans le enough)
  · intro all
    obtain ⟨j,mem,time⟩ := max_.1
    exact (time ticks).mp (all j mem)

theorem total_iff (valid : c.assumptions xs mem) :
    c.Total policy xs mem ↔ aligned c.worker xs ∧
      ∃ n, ∀ ticks, n ≤ ticks.length ↔ ∀ vote, Stops (c.run d cfg policy host xs mem vote ticks) := by
  constructor
  · intro h
    obtain ⟨n,max_⟩ := c.duration (cfg := cfg) valid h
    exact ⟨h.aligned,n,fun _ => c.sharp h.aligned max_⟩
  · rintro ⟨fit,n,max_⟩
    exact c.resolved fit valid ((max_ (List.range n)).mp (by simp))

end Catalog

end ViveProofs.Scheduling.Admission.Groups
