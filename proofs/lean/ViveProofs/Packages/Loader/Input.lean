-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Product

/-! A source index in a package product was retained by the logical pipeline using the supplied source overlay. -/
namespace ViveProofs.Packages.Loader

open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)

open Vive.Surface.Package (Inputs Prepared SourceIndex inputFiles)
open _root_.System (FilePath)
open ViveProofs.Diagnostics.Editor.Returned (then_ before given proceed)

abbrev Overlay := Std.HashMap String String
abbrev Units := List Vive.Compiler.Package.Unit
abbrev Catalog := Vive.Surface.Provider.Catalog

def input (r : SourceRequest) (files : Option Overlay) (root : FilePath) (choices : Vive.Source.Implementations) (templates : Vive.Surface.Frame.DeclarationFamilies) :=
  inputFiles root r.identity r.sources (r.logicalModules.getD []) (r.logicalImports.getD []) choices (files.getD {}) templates

def Supplied (deps : Units) (inputs : Inputs) (provider : Option Catalog) :=
  if inputs.usesProvider then ∃ api, declarations deps = .ok api ∧ provider = some (Vive.Surface.Provider.Catalog.ofInterface api)
  else provider = none

/-- Earlier logical admission behind a retained source index, with
    the underlying filesystem reader, overlays and dependency frames. -/
structure Input (r : SourceRequest) (deps : Units) (files : Option Overlay) (u : IO.RealWorld) (idx : SourceIndex) where
  root : FilePath
  choices : Vive.Source.Implementations
  templates : Vive.Surface.Frame.DeclarationFamilies
  offered : r.families = .ok templates
  middle : IO.RealWorld
  start : IO.RealWorld
  stop : IO.RealWorld
  inputs : Inputs
  frames : Vive.Surface.Frame.Callables
  provider : Option Catalog
  prepared : Prepared
  directory : Returned (IO.FS.realPath r.directory) u root middle
  called : dependencyCalls deps = .ok frames
  read : Returned (input r files root choices templates) start inputs stop
  source : Vive.Surface.Package.prepare inputs provider files.isSome frames = .ok prepared
  provided : Supplied deps inputs provider
  index : prepared.index? = some idx

private theorem relabel {op : IO α} {f : IO.Error → IO.Error} :
    Returned (EStateM.adaptExcept f op) u x v ↔ Returned op u x v := by
  cases e : op u <;> simp [Returned,EStateM.adaptExcept,e]

theorem loaded (run : Returned (admitSources r deps old overlay) u a v) (has : a.sources.index? = some info) :
    Nonempty (Input r deps overlay u info) := by
  unfold admitSources at run
  obtain ⟨sources,_,read,more⟩ := then_.mp run
  have left : sources.prepared.index? = some info := by
    cases sources
    dsimp only [LoadedSources.admit] at more
    obtain ⟨_,_,more⟩ := before.mp more
    repeat' first
      | (cases (given.mp more).1; exact has)
      | obtain ⟨_,_,_,more⟩ := then_.mp more
      | split at more
  clear more has
  unfold loadSources at read
  obtain ⟨root,mid,loc,read⟩ := then_.mp read
  obtain ⟨choices,_,_,read⟩ := then_.mp read
  obtain ⟨templates,available,read⟩ := before.mp read
  obtain ⟨frames,pass,read⟩ := before.mp read
  dsimp only at read
  by_cases e : (r.logicalModules.getD []).isEmpty
  · rw [if_pos e] at read
    simp only [proceed] at read
    obtain ⟨_,_,_,read⟩ := then_.mp read
    cases (given.mp read).1
    cases left
  · rw [if_neg e] at read
    obtain ⟨prepared,_,logical,more⟩ := then_.mp read
    have read := relabel.mp logical
    obtain ⟨inputs,_,load,read⟩ := then_.mp read
    by_cases enabled : inputs.usesProvider
    all_goals first
      | rw [if_pos enabled] at read
        obtain ⟨api,found,read⟩ := before.mp read
      | rw [if_neg enabled] at read
    all_goals
      simp only [proceed] at read
      have made := (Returned.lifted.mp read).1
      refine ⟨⟨root,choices,templates,available,mid,_,_,inputs,frames,_,prepared,loc,pass,load,made,?_,?_⟩⟩
      · unfold Supplied
        first | (rw [if_pos enabled]; exact ⟨_,by assumption,rfl⟩) | (rw [if_neg enabled])
      obtain ⟨_,_,_,read⟩ := then_.mp more
      cases (given.mp read).1
      exact left

end ViveProofs.Packages.Loader
