-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Preparation.Stages
import ViveProofs.Effects.Package.Preparation.Files
import ViveProofs.Effects.Package.Preparation.Pipeline
import ViveProofs.Effects.Package.Preparation.Targets
import ViveProofs.Effects.Package.Physical

/-! From the actual preparation stages to their local files, aligned
    declarations, physical forward pass and checked callable grants. -/
namespace ViveProofs.Effects.Package.Preparation
open Vive.Surface
open Vive.Surface.Package

abbrev Stages.inputs (t : Stages) := augmented t.sources.sources t.imported

theorem Run.targets (h : Run i provider retain deps t out) : Targets t.sources.targets := local_targets h.localUnits

theorem Run.fromFile (h : Run i provider retain deps t out) (mem : file ∈ i.units)
    (src : file.parsed = some parsed) (seen : d ∈ parsed.declarations)
    (kept : ∀ m, i.scope.module? file.module = .ok m → Prototypes.keep m d) :
    ∃ m ctx r, i.scope.module? file.module = .ok m ∧ ctx.owner = m ∧ ctx.file = file.disk ∧
      linkDeclaration ctx d = .ok r ∧ Physical.Present t.sources.sources file.disk r := by
  obtain ⟨⟨path,u⟩,hit,read⟩ := selected h.localUnits mem (by simp [src])
  obtain ⟨owner,ctx,mod,own,site,r,found,linked_⟩ := read.declaration src seen kept
  have name : path = file.disk := read.1
  exact ⟨owner,ctx,r,mod,own,site,linked_,u,name ▸ hit,found⟩

theorem Run.active (h : Run i provider retain deps t out) (exists_ : t.sources.sources ≠ #[]) :
    ∃ units p, Active i.scope t.sources.sources t.imported provider t.required.names units p ∧
      t.checked.pipeline = some p ∧ t.checked.env = p.checked.types := by
  obtain ⟨units,p,stage,eq⟩ := (active_iff exists_).mp h.checked
  exact ⟨units,p,stage,congrArg CheckedSources.pipeline eq,congrArg CheckedSources.env eq⟩

theorem Run.pipeline (h : Run i provider retain deps t out) (some_ : t.checked.pipeline = some p) :
    ∃ units, Active i.scope t.sources.sources t.imported provider t.required.names units p ∧ t.checked.env = p.checked.types :=
  from_pipeline h.checked some_

theorem entering (mem : Physical.Present t.sources.sources path d) : Physical.Present (Stages.inputs t) path d := by
  obtain ⟨u,unit,decl⟩ := mem
  exact ⟨u,Array.mem_append.mpr (.inl unit),decl⟩

private theorem populated (mem : Physical.Present xs path d) : xs ≠ #[] := by
  obtain ⟨_,unit,_⟩ := mem
  rintro rfl
  simp at unit

theorem Run.implementation (h : Run i provider retain deps t out) (local_ : Physical.Present t.sources.sources path r)
    (link : Implementation.Link ctx d shared bound #[] r) (src : Implementation.original? d = some b) (plain : Physical.Plain b)
    (one : Physical.Unshadowed t.inputs r) :
    ∃ p, t.checked.pipeline = some p ∧ ∃ row ∈ p.checked.functions, row.path = path ∧ row.decl = r ∧
      (Generation.LocalScope row ↔ Generation.InBody b) ∧ Implementation.Honors p.checked row shared bound := by
  obtain ⟨_,p,run,eq,_⟩ := h.active (populated local_)
  exact ⟨p,eq,Physical.implementation link src plain (entering local_) one run.forwards run.pipeline⟩

theorem Run.alias (h : Run i provider retain deps t out) (local_ : Physical.Present t.sources.sources path d)
    (one : Physical.Unshadowed t.inputs d) (source : d.value = .function fn) (forward : fn.body = .forwarding key_ args)
    (ground : fn.typeParameters = #[]) (pub : d.isPublic) :
    ∃ p, t.checked.pipeline = some p ∧ ∃ ds name base f, Physical.Expansion i.scope t.imported.env.signatures t.inputs d key_ ds name base f ∧
      ∃ row ∈ p.checked.functions, row.path = path ∧ row.decl = {d with value := .function f} ∧ row.effects = Effects.grants base.effects := by
  obtain ⟨_,p,run,eq,_⟩ := h.active (populated local_)
  exact ⟨p,eq,Physical.public_alias run.forwards (entering local_) one source forward ground pub run.pipeline⟩

end ViveProofs.Effects.Package.Preparation
