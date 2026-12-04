-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Sources
import ViveProofs.Effects.Package.Preparation.Stages

/-! Every successful package preparation has supplied the exact
    external definition units to its source collection. Consumer
    identity comes from the first local module in the manifest. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs Interface RequiredUnits memberName linked)

theorem disk_included {inputs : Inputs} (member : file ∈ inputs.units) : file.disk ∈ inputs.occupied := by
  simp only [Inputs.occupied,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_append,List.mem_map]
  exact .inl ⟨file,Array.mem_toList.mpr member,rfl⟩

theorem disjoint {inputs : Inputs} (got : RequiredUnits.load inputs.scope inputs.localModules inputs.occupied = .ok req)
    (member : file ∈ inputs.units) (unit : (p,u) ∈ req.units) : p ≠ file.disk := by
  intro same
  exact ((load_iff ..).mp got).available unit (same.symm ▸ disk_included member)

theorem local_iff (inputs : Inputs) (o : String) :
    o ∈ inputs.localModules ↔ ∃ m ∈ inputs.modules, m.origin = o := by
  simp [Inputs.localModules,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

theorem identity {inputs : Inputs} (first : inputs.modules[0]? = some m) : inputs.consumer = m.package := by
  simp [Inputs.consumer,first]

theorem package_load {inputs : Inputs} (run : Vive.Surface.Package.prepare inputs provider syntax_ deps = .ok prepared) :
    ∃ out, Read inputs.scope inputs.localModules (entries inputs.scope) {} out inputs.occupied := by
  obtain ⟨_,pass⟩ := Effects.Package.Preparation.stages run
  exact ⟨_,(load_iff ..).mp pass.required⟩

theorem Read.bound {key name : String} (h : Read scope locals (entries scope) {} out occupied)
    (module_ : scope.modules[key]? = some m) (scheme : m.schemes[name]? = some t) :
    out.names.contains (memberName m.package m.name name) = true :=
  (h.registered _).mpr ⟨⟨m,name,t⟩,(entry_iff ..).mpr ⟨⟨_,module_⟩,scheme⟩,rfl⟩

theorem Read.imported {key name : String} (h : Read scope locals (entries scope) {} out occupied)
    (module_ : scope.modules[key]? = some m) (scheme : m.schemes[name]? = some t) (external : m.origin ∉ locals) :
    ∃ u, linked scope m (RequiredUnits.path m name occupied) t.unit = .ok u ∧ (RequiredUnits.path m name occupied,u) ∈ out.units := by
  let r := Entry.mk m name t
  have stored : r ∈ entries scope := (entry_iff ..).mpr ⟨⟨key,module_⟩,scheme⟩
  obtain ⟨u,ok⟩ := h.ready r stored external
  exact ⟨u,ok,(h.input ..).mpr ⟨r,stored,external,rfl,ok⟩⟩

end ViveProofs.Inference.Package.Workers
