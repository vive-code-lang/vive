-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Transport

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Packet)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Interleaving

/-- Launch decisions belong to authored invocation paths.
    Each subset of those named observations may be refused. -/
def Produces (src : Result Frontend) (name : String) (policy : RunPolicy) (args : Actuals)
    (m : Memory) (v : Option Packet) (final : Memory) :=
  ∃ s, expand src name = .ok s ∧ Groups.Produces (.ok s) name s.parents policy args m v final

namespace Certificate
variable (c : Certificate src compiled root target nominal) {d : Hosted.Driver σ}

private theorem source_iff :
    Produces src root policy xs mem v final ↔
      ∃ ds, ds.Sublist (Groups.keys c.groups.jobs) ∧ Produced (expand src root) root policy ds xs mem v final := by
  have scopes : Groups.listed c.groups.original.front c.groups.original.front.parents = .ok (Groups.keys c.groups.jobs) :=
    c.groups.parsed
  simp [Produces,Groups.Produces,c.groups.original.resolved,scopes]

private theorem target_iff :
    HostResult compiled target policy d cfg h xs mem v final ↔ ∃ vote, Runs c.graph c.worker policy d cfg h vote xs mem v final := by
  simp [HostResult,c.built,c.selected,-Checked.findProc?_eq,c.found]

/-- Calls to the same task parent from different source sites
    may receive independent decisions. The selected machine
    executes its original, shared worker graph and consults
    the host at the actual worker state and scheduler tick. -/
theorem results (ok : c.assumptions xs mem) :
    Produces src root policy xs mem v final ↔ HostResult compiled target policy d cfg h xs mem v final := by
  rw [c.source_iff,c.target_iff]
  constructor
  · rintro ⟨ds,sub,ran⟩
    obtain ⟨j,hit,rfl⟩ := (Groups.keys_iff c.groups.jobs).mp ((Groups.sublist _).mpr sub)
    let cert := c.groups.cases j hit
    obtain ⟨align,n,copy_⟩ := Instance.consecutive (driver := c.projection.provider d) (cfg := cfg) (host := h) cert (ok j hit) ran
    obtain ⟨vote,run⟩ := c.delivered List.nodup_range copy_
    exact ⟨vote,c.fits.mpr align,_,run⟩
  · rintro ⟨vote,align,ticks,run⟩
    have copy_ := c.replayed align run
    exact (c.groups.possibilities ok).mpr ⟨c.projection.choices vote,c.fits.mp align,ticks,copy_⟩

end Certificate

end ViveProofs.Scheduling.Admission.Paths
