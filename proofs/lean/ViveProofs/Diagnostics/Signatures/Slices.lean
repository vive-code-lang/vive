-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.SliceGroup
import ViveProofs.Diagnostics.Signatures.Resident
import Vive.Core.SourceScope.Visibility

/-! Positions of slice workers, generated pair wrappers and selected resident editors. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

private theorem groups {ps : List Proc}
    (ok : ps.mapM (lowerProc records scope ids targets n pairs bound) = .ok gs) :
    Inventory ps deps (gs.flatMap Group.members) := by
  intro p mem
  obtain ⟨g,from_,one⟩ := List.mem_flatMap.mp mem
  obtain ⟨d,parent,read⟩ := Result.mapM_produced ok from_
  obtain ⟨kept,extras⟩ := generated read
  rcases List.mem_cons.mp one with rfl | wrapper
  · exact .retained d parent kept
  · obtain ⟨shape,loc⟩ := extras _ wrapper
    exact shape.issued (.original d (List.mem_append_left _ parent) (.inl loc))

private theorem declaration {selectors : List Proc} (bound : ProcedureScope.bind ps stable = .ok local_)
    (ready : local_.addImports selectors = .ok scope) (hit : scope.resolve origin name = .ok q) :
    OriginSite (ps ++ selectors) q.location := by
  cases (ProcedureScope.resolve_iff bound ready).mp hit with
  | here local_ =>
    rw [ProcedureScope.installed_shape bound local_.1]
    exact .original _ (List.mem_append_left _ local_.1) (.inl rfl)
  | exported _ public_ => exact .original _ public_.1 (.inl rfl)

theorem sliced (ok : ExclusiveSlices.lower p hs es name keep = .ok (out,workers,authored,rs)) :
    Inventory p.procs (hs ++ es.map (·.source)) out.procs := by
  cases emission ok with
  | unchanged => exact Inventory.refl _
  | expanded _ _ install scope added made ops =>
    refine Inventory.append.mpr ⟨?_,groups made⟩
    intro d mem
    cases ops d mem with
    | kernel h =>
      refine Adapter.issued (.fixed h.operands h.locations) (.intrinsic ?_)
      rcases h.site with e|e|e <;> rw [e] <;> constructor
    | editor hit =>
      obtain ⟨_,_,parent,found,site⟩ := editors added _ hit
      rw [placed_shape]
      exact .adapter (ordinary site.wide) site.uniform (site.location ▸ declaration install scope found)

theorem slices (ok : ExclusiveSlices.lower p hs es name keep = .ok (out,workers,authored,rs)) :
    Links p.procs out.procs := (sliced ok).links

end ViveProofs.Diagnostics.Signatures
