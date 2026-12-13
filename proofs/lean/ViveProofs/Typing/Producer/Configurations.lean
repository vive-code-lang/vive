-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.IssuedProjection
import Vive.Core.HostOwned

/-! Binding host metadata preserves the procedures produced by declaration
    elaboration, so the compiler typing law applies with or without grants. -/
namespace ViveProofs.Typing.Producer.IssuedProjection

open Vive.Core

private theorem checked_grant {g : HostOwned.Grant} {record : Option Record}
    (hit : g.check record = .ok ()) :
    ∃ r, record = some r ∧ r.isHostOwned = true ∧ r.isResource = false ∧
      r.origin = g.origin ∧ HostOwned.validBinding g.binding = true := by
  cases record with
  | none => simp [HostOwned.Grant.check] at hit
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp [HostOwned.Grant.check] at hit
    split at hit <;> try contradiction
    rename_i owns
    split at hit <;> try contradiction
    exact ⟨owns.1.1, owns.1.2, owns.2, by assumption⟩

/-- Each grant names a distinct opaque type. Its first declaration belongs
    to the specified module. Only the requested bindings change. -/
theorem granted_records {p raw : Program} {gs : List HostOwned.Grant}
    (bound : HostOwned.bind p gs = .ok raw) :
    (gs.map HostOwned.Grant.declaration).Nodup ∧
    (∀ g ∈ gs, ∃ r, p.records.find? (·.name == g.declaration) = some r ∧
      r.isHostOwned = true ∧ r.isResource = false ∧ r.origin = g.origin ∧
      HostOwned.validBinding g.binding = true) ∧
    raw = { p with records := p.records.map fun r =>
      (gs.find? (·.declaration == r.name)).elim r fun g => { r with hostBinding := some g.binding } } := by
  unfold HostOwned.bind at bound
  match gs with
  | [] => cases bound; simp
  | [g] =>
    obtain ⟨_, hit, result⟩ := Result.bind_ok bound
    refine ⟨by simp, by simpa using checked_grant hit, ?_⟩
    cases result
    congr 1
    apply List.map_congr_left
    intro r _
    by_cases h : g.declaration = r.name <;> simp [h]
  | g :: h :: gs =>
    dsimp only at bound
    split at bound <;> try contradiction
    rename_i id index
    obtain ⟨distinct,rfl⟩ := Vive.Analysis.NameIndex.checked_iff.mp index
    obtain ⟨_, all, result⟩ := Result.bind_ok bound
    refine ⟨distinct, ?_, by cases result; rfl⟩
    intro g member
    simp only [Vive.Analysis.NameIndex.first,ite_self] at all
    have hit := Result.forM_ok all member
    exact checked_grant hit

theorem grants (metadata : String) (declaration : String → String → String := fun _ name => name) :
    KeepsProcedures (HostOwned.bindMetadata metadata (declaration := declaration)) := by
  intro p raw h
  unfold HostOwned.bindMetadata at h
  obtain ⟨_, _, h⟩ := Result.bind_ok h
  rw [(granted_records h).2.2]

theorem configured (metadata : Option String) : KeepsProcedures (metadata.elim pure HostOwned.bindMetadata) := by
  cases metadata
  · exact plain
  · exact grants _

end ViveProofs.Typing.Producer.IssuedProjection

