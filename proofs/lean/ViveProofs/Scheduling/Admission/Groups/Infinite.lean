-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Duration
import ViveProofs.Scheduling.Admission.Infinite

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
open Vive.Compiler.Correspondence.Scheduling (driven Diverges)
variable {α : Type} [Origin α] {src : Result α}

namespace Catalog
variable (c : Catalog src compiled root target nominal selection) {d : Hosted.Driver σ}

theorem missing (h : ¬c.Total policy xs m) :
    ∃ j ∈ c.allMasks, ¬Terminates src root policy (keys j) xs m := by
  apply Classical.byContradiction
  intro complete
  exact h (fun j hit => Classical.byContradiction fun no => complete ⟨j,hit,no⟩)

abbrev initial (xs : Actuals) (m : Memory) (host : σ) := ((c.start xs m).1,(c.start xs m).2,host)

theorem endless (fit : aligned c.worker xs) (h : c.assumptions xs m) (hit : j ∈ c.allMasks)
    (absent : ¬Terminates src root policy (keys j) xs m) :
    Endless d c.original.graph cfg policy (fixed (mask j)) (c.initial xs m host) := by
  intro ticks
  obtain ⟨t,z,run⟩ := c.ready (driver := d) (cfg := cfg) (policy := policy) (mem := m)
    (host := host) (ticks := ticks) (vote := fixed (mask j)) fit
  refine ⟨(t,z),run,?_⟩
  cases t <;> try rfl
  exact (absent (Instance.resolves (c.cases j hit) fit (h j hit) ⟨_,_,_,_,run⟩)).elim

theorem diverges_iff (fit : aligned c.worker xs) (h : c.assumptions xs m) :
    ¬c.Total policy xs m ↔ ∃ vote, Diverges (driven d c.original.graph cfg policy vote) (c.initial xs m host) := by
  constructor
  · intro no
    obtain ⟨j,hit,absent⟩ := c.missing no
    exact ⟨fixed (mask j),(c.endless fit h hit absent).infinite⟩
  · rintro ⟨vote,inf⟩ all
    obtain ⟨n,bound⟩ := c.duration (cfg := cfg) h all
    obtain ⟨ticks,len,bad⟩ := live_prefix inf n
    exact bad ((c.sharp fit bound).mp (Nat.le_of_eq len.symm) vote)

end Catalog

end ViveProofs.Scheduling.Admission.Groups
