-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Duration
import ViveProofs.Scheduling.Admission.Groups.Infinite
import ViveProofs.Scheduling.Copies.Stream

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
open Vive.Compiler.Correspondence.Scheduling (driven Diverges)

namespace Certificate
variable (c : Certificate src compiled root target nominal) {d : Hosted.Driver σ}

abbrev boot (xs : Actuals) (m : Memory) (h : σ) := ((c.start xs m).1,(c.start xs m).2,h)

/-- When the lexical interpreter cannot finish every pattern,
    a single infinite stream of grant bits keeps a worker alive
    on consecutive turns of the original scheduler. -/
theorem stream (fit : aligned c.worker xs) (h : c.assumptions xs m) (fail : ¬Complete src root policy xs m) :
    ∃ bits : Nat → Bool, Copies.Stream d c.graph cfg policy (fun i _ => bits i) (c.boot xs m host) := by
  obtain ⟨j,hit,missing⟩ := c.groups.missing (mt c.complete_iff.mpr fail)
  have more := c.groups.endless (d := c.projection.provider d) (cfg := cfg) (host := host) (c.fits.mp fit) h hit missing
  obtain ⟨bits,raw⟩ := c.projection.unending c.located (Copies.stream more)
  refine ⟨bits,?_⟩
  simp only [boot,start,c.initial]
  exact raw

/-- Absence of a complete lexical outcome list at every
    evaluation depth is equivalent to an infinite run under
    some fixed host voter and stream of worker selections. -/
theorem diverges_iff (fit : aligned c.worker xs) (h : c.assumptions xs m) :
    ¬Complete src root policy xs m ↔ ∃ vote, Diverges (driven d c.graph cfg policy vote) (c.boot xs m host) := by
  constructor
  · intro no
    obtain ⟨bits,s⟩ := c.stream (d := d) (cfg := cfg) (host := host) fit h no
    exact ⟨fun i _ => bits i,s.infinite⟩
  · rintro ⟨vote,inf⟩ done
    obtain ⟨_,n,limit⟩ := (c.total_iff (d := d) (cfg := cfg) (h := host) h).mp done
    obtain ⟨ts,len,more⟩ := live_prefix inf n
    exact more (limit.sufficient ts (Nat.le_of_eq len.symm) vote)

end Certificate

end ViveProofs.Scheduling.Admission.Paths
