-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.SliceGroup
import ViveProofs.Diagnostics.Signatures.Resident
import Vive.Core.SourceScope.Visibility

/-! Positions of slice workers, generated pair wrappers and selected resident editors. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

private theorem groups {ps : List Proc} {why : Proc → String → String}
    (ok : ps.mapM (fun d => (lowerProc records scope ids targets n pairs bound d).mapError (why d)) = .ok gs) :
    Inventory ps deps (gs.flatMap Group.members) := by
  intro p mem
  obtain ⟨g,from_,one⟩ := List.mem_flatMap.mp mem
  obtain ⟨d,parent,read⟩ := Result.mapM_produced ok from_
  cases h : lowerProc records scope ids targets n pairs bound d <;> simp [h,Except.mapError] at read
  obtain ⟨kept,extras⟩ := generated (read ▸ h)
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

private def Built (sources : List Proc) (w : Proc) := Adapter w ∧ OriginSite sources w.location

private def Made (sources ps : List Proc) := ∀ w ∈ ps, Built sources w

private theorem selectedEdits (bound : ProcedureScope.bind ps stable = .ok local_)
    (ready : local_.addImports imports = .ok scope)
    (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    Made (ps ++ imports) (edits_.map Prod.fst) := by
  intro q member
  obtain ⟨pair,hit,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,_,d,found,site⟩ := editors ok _ hit
  exact ⟨site.toAdapter,site.location ▸ declaration bound ready found⟩

private theorem ops (useSwap : Bool) (edits_ : List Proc) (a b : Proc)
    (origin : Made xs edits_) (first : Built xs a) (second : Built xs b) :
    Made xs (a :: ((if useSwap then [b] else []) ++ edits_)) := by
  cases useSwap <;> simp [Made,first,second] <;> exact origin

private theorem package (ds : List Proc) (name : String) (valid : Made (xs ++ deps) ds) :
    Inventory xs deps (if name.isEmpty then ds else ds.map fun d =>
      if d.origin == "<mutslice>" then {d with origin := name ++ "/<mutslice>"} else d) := by
  split
  · exact fun d m => (valid d m).1.issued (valid d m).2
  intro d mem
  obtain ⟨_,old,rfl⟩ := List.mem_map.mp mem
  obtain ⟨adapter,site⟩ := valid _ old
  split <;> exact .adapter (ordinary adapter.wide) adapter.uniform site

theorem sliced (ok : ExclusiveSlices.lower p hs es name keep = .ok (out,workers,authored,rs)) :
    Inventory p.procs (hs ++ es.map (·.source)) out.procs := by
  simp only [ExclusiveSlices.lower,pure_bind] at ok
  split at ok
  · obtain ⟨_,install,ok⟩ := Result.bind_ok ok
    obtain ⟨_,scope,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨_,_⟩,edit,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,made,ok⟩ := Result.bind_ok ok
    have inputs := groups (deps := hs ++ es.map (·.source)) made
    have extras := selectedEdits install scope edit
    cases Except.ok.inj ok
    refine Inventory.append.mpr ⟨?_,inputs⟩
    apply package _ name
    exact ops _ _ _ _ extras ⟨.fixed rfl rfl,.exchange⟩ ⟨.fixed rfl rfl,.swap⟩
  · cases Except.ok.inj ok
    exact Inventory.refl _

theorem slices (ok : ExclusiveSlices.lower p hs es name keep = .ok (out,workers,authored,rs)) :
    Links p.procs out.procs := (sliced ok).links

end ViveProofs.Diagnostics.Signatures
