-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Dispatch

/-! Extent assumptions belong to a specific physical label. Entering
    a worker establishes its prologue guards. Each subsequent edge
    passes earlier facts or proves the new facts locally. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {f : Member p texts}

theorem initialScope (ok : Allowed f.gates start) : Allowed (f.under f.worker.entry) start := by
  simpa [Member.under,f.areas.initial] using ok

theorem carryExtent (ok : Allowed (f.under loc) start) (hit : f.worker.fetch loc = some b) (edge : dst ∈ b.targets)
    (extra : Allowed (C.Views.offered f.worker.vars dst b) start) : Allowed (f.under dst) start := by
  have flow := f.areas.next hit edge
  apply List.all_eq_true.mpr
  intro x hx
  rcases List.mem_append.mp hx with root | local_
  · exact List.all_eq_true.mp ok _ (List.mem_append_left _ root)
  rcases List.mem_append.mp (flow local_) with first | added
  · exact List.all_eq_true.mp ok _ (List.mem_append_right _ first)
  · exact List.all_eq_true.mp extra _ added

theorem continueAt (ok : Allowed (f.under loc) start) (hit : f.worker.fetch loc = some b)
    (ran : b.eval f.worker.vars slots heap = some (.running u)) : Allowed (f.under u.label) start := by
  exact carryExtent ok hit (C.Views.Block.successor ran).1 (by rw [C.Views.ordinaryOffer ran]; rfl)

end ViveProofs.Renderer.Views.Group
