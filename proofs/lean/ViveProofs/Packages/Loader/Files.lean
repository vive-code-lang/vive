-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Input
import ViveProofs.Effects.Package.Manifest.Origin

/-! The package loader gets each parsed implementation from the selected physical file and overlay. -/
namespace ViveProofs.Packages.Loader

open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)

open Vive.Surface.Package (InputFile)
open _root_.System (FilePath)
open ViveProofs.Effects.Package.Manifest (runtime input_files Captured Opened Located Parsed)

theorem Input.capture (h : Input r deps files u idx) : ∃ t,
    Opened runtime h.root r.identity (r.logicalModules.getD []) h.choices (files.getD {}) t.access h.templates t.deps ∧
    Captured runtime r.identity r.sources (r.logicalModules.getD []) (r.logicalImports.getD []) t h.inputs :=
  input_files ⟨_,_,h.read⟩

theorem Input.unique_files (h : Input r deps files u idx) : (h.inputs.units.toList.map InputFile.disk).Nodup := by
  obtain ⟨_,_,cap⟩ := h.capture
  exact cap.distinct_files

def Acquired (overlay : Overlay) (dir : FilePath) (file : InputFile) :=
  ∃ root path, runtime.Returns (IO.FS.realPath dir) root ∧
    Located runtime overlay root file.disk path file.contents ∧ Parsed file.disk path file.contents file.parsed file.framed

/-- The contents of every retained parsed input were read under its
    canonical package path, with precedence given to the supplied
    overlay there. Both the strict and paired parser paths are covered. -/
theorem Input.source_file (h : Input r deps files u idx) (mem : f ∈ h.inputs.units) (has : f.parsed = some p) :
    Acquired (files.getD {}) h.root f := by
  obtain ⟨trace,access,cap⟩ := h.capture
  obtain ⟨b,unit,e,seen,rfl⟩ := cap.file_iff.mp mem
  have loads := (cap.catalog.admitted b unit).events
  obtain ⟨⟨mode,key⟩,_,eq,ok⟩ := loads.arrays.mem_right (show e ∈ b.events.toArray by simpa using seen)
  change e.file.disk = key at eq
  subst key
  cases mode
  · cases has.symm.trans ok.2
  · exact ⟨trace.access.root,e.path,access.root,access.located ok.1,ok.2⟩

end ViveProofs.Packages.Loader
