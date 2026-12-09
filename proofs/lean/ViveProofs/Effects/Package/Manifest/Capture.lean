-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Dependencies
import ViveProofs.Effects.Package.Manifest.Opening
import ViveProofs.Effects.Package.Manifest.Enrollment

/-! The assembly trace for the real package input path, including
    the source replies, decoded dependencies and final export closure. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access Registry load dependencies)
open Vive.Core.Result (bind_ok)

structure Trace (M : Type → Type) where
  access : Access M
  deps : Scope
  bundles : List Bundle
  registry : Registry

def Trace.scope (t : Trace M) := t.registry.scope t.deps

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M]

structure Captured (o : Observation M) (pkg : String) (ordinary : List String) (specs : List ModuleSpec)
    (docs : List Lean.Json) (t : Trace M) (out : Inputs) : Prop where
  identity : t.access.identity = pkg
  deps : dependencies docs = .ok t.deps
  catalog : Enrollment o t.access specs (initial ordinary) t.registry t.bundles
  closed : closeExports t.scope t.registry.modules = .ok (out.scope,out.modules)
  units : out.units = t.registry.files.units
  paths : out.paths = t.registry.files.paths
  calls : out.frameCalls = t.registry.files.frameCalls

variable {o : Observation M}

theorem capture (pass : dependencies docs = .ok dep) (result : o.Returns (load r ordinary specs dep) out) :
    ∃ t : Trace M, t.access = r ∧ Captured o r.identity ordinary specs docs t out := by
  unfold load at result
  obtain ⟨reg,run,done_⟩ := o.then_ result
  obtain ⟨bs,entries⟩ := enrollment run
  have finish := o.check done_
  unfold Registry.finish at finish
  obtain ⟨⟨_,_⟩,fw,finish⟩ := bind_ok finish
  cases finish
  exact ⟨⟨r,dep,bs,reg⟩,rfl,rfl,pass,entries,fw,rfl,rfl,rfl⟩

theorem input_files (ok : runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay templates) out) :
    ∃ t, Opened runtime dir pkg specs choices overlay t.access templates t.deps ∧ Captured runtime pkg ordinary specs docs t out := by
  obtain ⟨r,chosen,reader,dep,run⟩ := opened runtime ok
  obtain ⟨t,eq,trace⟩ := capture dep run
  have aligned : t.deps = chosen := Except.ok.inj (trace.deps.symm.trans dep)
  exact ⟨t,by rw [aligned,eq]; exact reader,reader.identity ▸ trace⟩

namespace Captured

variable {pkg : String} {ordinary : List String} {specs : List ModuleSpec} {docs : List Lean.Json} {t : Trace M} {out : Inputs}
variable (c : Captured o pkg ordinary specs docs t out)

include c

theorem registered : Registered pkg ordinary t.registry := c.identity ▸ c.catalog.valid ordinary Registered.begin_

theorem source_scope : Coherent t.scope ∧ Loaded t.scope t.registry.modules :=
  prepared_scope _ _ (coherent c.deps) c.registered.addresses.origins true

theorem batch : Batch t.scope t.registry.modules out.scope out.modules :=
  close_exports c.source_scope.1 c.source_scope.2 c.closed

theorem exported : Coherent out.scope ∧ Named out.scope out.modules ∧ Addresses pkg out.modules.toList :=
  local_closure (coherent c.deps) c.registered.addresses c.closed

theorem modules : t.registry.modules.toList = t.bundles.map Bundle.catalog := c.catalog.modules

theorem units_eq : out.units.toList = files t.bundles := by rw [c.units]; exact c.catalog.units

theorem paths_eq : out.paths.toList = pathsOf t.access.root t.bundles := by rw [c.paths]; exact c.catalog.paths

theorem distinct_files : (out.units.toList.map InputFile.disk).Nodup := by rw [c.units]; exact c.registered.unique.distinct

theorem fresh (mem : file ∈ out.units) : file.disk ∉ ordinary := by
  rw [c.units] at mem
  exact c.registered.unique.separate _ (List.mem_map.mpr ⟨file,Array.mem_toList.mpr mem,rfl⟩)

theorem incoming (mem : b ∈ t.bundles) : b.catalog ∈ t.registry.modules := by
  rw [←Array.mem_toList,c.modules]; exact List.mem_map.mpr ⟨_,mem,rfl⟩

theorem module_ (mem : b ∈ t.bundles) : ∃ m ∈ out.modules,
    m.package = pkg ∧ m.name = b.spec.name ∧ Closed t.scope b.catalog m ∧ out.scope.module? b.spec.name = .ok m := by
  obtain ⟨m,member,close⟩ := c.batch.modules.mem_left (c.incoming mem)
  have own : m.name = b.spec.name := by rw [close.header]; exact (c.catalog.admitted _ mem).address.2
  exact ⟨m,member,c.exported.2.2.2 m (Array.mem_toList.mpr member),own,close,own ▸ c.exported.2.1.resolve c.exported.1 member⟩

theorem public_source (mem : m ∈ out.modules) : ∃ b ∈ t.bundles, Closed t.scope b.catalog m := by
  obtain ⟨src,prior,done_⟩ := c.batch.modules.mem_right mem
  rw [←Array.mem_toList,c.modules] at prior
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp prior
  exact ⟨_,hit,done_⟩

theorem file_iff : file ∈ out.units ↔ ∃ b ∈ t.bundles, ∃ e ∈ b.events, e.file = file := by
  rw [←Array.mem_toList,c.units_eq]
  simp only [files,records,List.mem_flatMap,List.mem_map]

theorem file_owner (mem : file ∈ out.units) : ∃ b ∈ t.bundles, ∃ e ∈ b.events, e.file = file ∧
    file.module = b.spec.name ∧ ∃ m ∈ out.modules, m.name = file.module ∧ out.scope.module? file.module = .ok m ∧
      Closed t.scope b.catalog m := by
  obtain ⟨b,seen,e,ev,rfl⟩ := c.file_iff.mp mem
  obtain ⟨m,hit,_,name,closed,lookup⟩ := c.module_ seen
  have same := (c.catalog.admitted _ seen).owner ev
  exact ⟨b,seen,e,ev,rfl,same,m,hit,name.trans same.symm,same.symm ▸ lookup,closed⟩

theorem known (owner : Known t.scope m) : (∃ b ∈ t.bundles, b.catalog = m) ∨ Archived docs m := by
  unfold Trace.scope Registry.scope at owner
  rw [←Array.foldl_toList,c.modules] at owner
  exact (enrolled_owner _ owner).imp List.mem_map.mp (archive c.deps)

end Captured
end ViveProofs.Effects.Package.Manifest
