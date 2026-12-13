-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Host
import ViveProofs.Packages.Codec.Selection.Offered

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

open Vive.Compiler.Package (link invokeReference referenceProgram)

theorem reference_ready (given : Supplies us) (used : referenceProgram us bytes selectors = .ok p) : Headers p := by
  unfold referenceProgram at used
  obtain ⟨u,merged,used⟩ := Result.bind_ok used
  dsimp only at used
  split at used
  · contradiction
  · simp only [pure_bind] at used
    obtain ⟨ground,linked,bound⟩ := Result.bind_ok used
    have linked_ : link us = .ok ground := by simpa only [link,merged,bind,Except.bind] using linked
    exact bound_headers (offered_link given linked_) bound

/-- Exact reply from the package `run` command after the first read,
    for every public input, declared entry range and fuel supply. -/
theorem reference_call (given : Supplies us) (root : String) :
    (reopen us >>= fun units => invokeReference units root ins fuel bytes names selectors) =
      invokeReference us root ins fuel bytes names selectors :=
  invoke (fun _ used => reference_ready given used) root

def plan (us : List Image) (roots : List String) := link us >>= (·.specializeRoots roots)

/-- Selection for all native roots in one link. An empty naming table
    identifies worker reuse. Regeneration yields structurally identical
    procedures with an identical assignment of symbols. -/
theorem roots (given : Supplies us) (rs : List String) :
    (reopen us >>= fun units => plan units rs) = (plan us rs).map selected := by
  unfold plan
  rw [←bind_assoc,reopened_link,then_map,map_then]
  cases h : link us
  · rfl
  · exact specialize_roots (offered_link given h) rs

theorem selected_traces (prod : NamedGraph) :
    Surface.Traces (selected prod).1 root policy o args m state trace after final ↔
    Surface.Traces prod.1 root policy o args m state trace after final := by
  unfold selected
  split
  · exact Execution.traces_iff
  · rfl

theorem package_trace (given : Supplies us) (rs : List String) :
    (∃ q, (reopen us >>= fun units => plan units rs) = .ok q ∧ Surface.Traces q.1 root policy o args m state trace after final) ↔
    (∃ p, plan us rs = .ok p ∧ Surface.Traces p.1 root policy o args m state trace after final) := by
  rw [roots given]
  cases plan us rs with
  | error => simp [Except.map]
  | ok p => simpa [Except.map] using (selected_traces p)

end ViveProofs.Packages.Codec.Select
