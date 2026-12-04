-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Sources
import Vive.Core.Result

/-! Intermediate witnesses from the production package compiler.
    They connect the same inputs, checked types, physical ABI table,
    logical headers and emitted files, including syntax retention. -/
namespace ViveProofs.Effects.Package.Preparation
open Vive.Surface
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)

structure Stages where
  imported : ImportedTypes
  required : RequiredUnits
  sources : LocalUnits
  checked : CheckedSources
  physical : PhysicalMembers
  files : Materialized

def Stages.published (t : Stages) (inputs : Inputs) := Publication.build inputs.scope t.checked.env inputs.modules

structure Run (inputs : Inputs) (provider : Option Provider.Catalog) (retain : Bool)
    (deps : Frame.Callables) (t : Stages) (out : Prepared) : Prop where
  imported : ImportedTypes.load inputs.scope = .ok t.imported
  required : RequiredUnits.load inputs.scope inputs.localModules inputs.occupied = .ok t.required
  localUnits : LocalUnits.load inputs t.imported.env deps t.required.units = .ok t.sources
  checked : CheckedSources.read inputs.scope t.sources.sources t.imported provider t.required.names = .ok t.checked
  prototypes : t.sources.prototypes.forM (Prototype.check inputs.scope t.checked.env) = .ok ()
  physical : PhysicalMembers.load t.imported.env.signatures t.checked.env inputs.scope = .ok t.physical
  materialize : Vive.Surface.Package.materialize inputs t.checked.env t.checked.pipeline t.required
    t.sources.privateNames t.sources.targets t.physical (t.published inputs).sealed retain = .ok t.files
  logical : out.logical = (t.published inputs).logical
  index : out.index? = t.files.index?
  compiled : out.compiled = t.files.compiled
  signatures : out.signatures = t.files.signatures
  privateNames : out.privateNames = t.sources.privateNames
  scope : out.scope = inputs.scope
  paths : out.paths = inputs.paths

theorem stages (ok : prepare inputs provider retain deps = .ok out) : ∃ t, Run inputs provider retain deps t out := by
  unfold prepare at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨bundle,group_,ok⟩ := bind_ok ok
  unfold Inputs.declarations at group_
  obtain ⟨imported,read,group_⟩ := bind_ok group_
  obtain ⟨required,names,group_⟩ := bind_ok group_
  obtain ⟨sources,linked,group_⟩ := bind_ok group_
  obtain ⟨checked,pass,group_⟩ := bind_ok group_
  obtain ⟨physical,abi,group_⟩ := bind_ok group_
  cases Except.ok.inj group_
  obtain ⟨⟨⟩,skips,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨files,emit,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨⟨imported,required,sources,checked,physical,files⟩,read,names,linked,pass,skips,abi,emit,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ViveProofs.Effects.Package.Preparation
