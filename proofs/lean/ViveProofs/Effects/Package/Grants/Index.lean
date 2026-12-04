-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Pipeline
import ViveProofs.Inference.Package.Workers.Placement

/-! The package's retained source index exposes its checked rows.
    At each public registry key the indexed mask is the declared
    grant, including grants inherited by nested forwarders. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package

theorem retained (h : Preparation.Run i provider true deps t out) :
    ∃ idx, out.index? = some idx ∧ idx.units = i.units ∧ idx.types = t.checked.env ∧
      idx.functions = (t.checked.pipeline.map (fun p => p.checked.functions)).getD #[] := by
  have built := h.materialize
  rw [h.index]
  cases hit : t.checked.pipeline <;> rw [hit] at built
  · simp [materialize,pure,Except.pure] at built
    rw [←built]
    exact ⟨_,rfl,rfl,rfl,rfl⟩
  exact Inference.Package.Workers.retained built


theorem index_grants (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider true deps = .ok out) :
    ∃ idx, out.index? = some idx ∧ ∀ row ∈ idx.functions, ∀ m, Known i.scope m → ∀ (n : String) hdr,
      m.members[n]? = some hdr → hdr.public → row.decl.name.text = key m n → row.effects = Effects.grants (some hdr.effects) := by
  obtain ⟨t,run,all_⟩ := input_grants read ok
  obtain ⟨idx,some_,_,_,rows⟩ := retained run
  refine ⟨idx,some_,?_⟩
  rw [rows]
  cases hit : t.checked.pipeline
  · simp
  exact fun row mem m known n hdr slot pub eq => (all_ _ hit m known n hdr slot pub row mem eq).1

end ViveProofs.Effects.Package.Grants
