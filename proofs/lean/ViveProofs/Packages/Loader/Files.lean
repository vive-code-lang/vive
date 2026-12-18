-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Input
import ViveProofs.Surface.Files

/-! Package translation uses the file reader for each captured text in
    order. Qualified labels preserve the worker's defining file. -/
namespace ViveProofs.Packages.Loader
open Vive.Compiler.Package
open Vive.Surface.Package (Inputs)
open Vive.Source (Files Module)
open Vive.Core.Result (bind_ok)

def lowered (i : Inputs) (files : Files) (src : String × String) :=
  (files.moduleAt src.1 src.2 (some (sourceOrigin i))).map (moduleLabels i src.1)

theorem modules_iff (i : Inputs) (files : Files) (modules : List Module) :
    boundModules i files = .ok modules ↔ files.texts.map (lowered i files) = modules.map Except.ok := by
  rw [boundModules,ViveProofs.Surface.mapModules_eq]
  apply Vive.Core.Result.mapM_ok_iff

theorem source_module (pass : boundModules i files = .ok modules) (mem : unit ∈ modules) :
    ∃ path text original, (path,text) ∈ files.texts ∧
      files.moduleAt path text (some (sourceOrigin i)) = .ok original ∧
      unit = moduleLabels i path original ∧ unit.file = original.file := by
  have found : Except.ok unit ∈ files.texts.map (lowered i files) := by
    rw [(modules_iff ..).mp pass]
    exact List.mem_map.mpr ⟨unit,mem,rfl⟩
  obtain ⟨⟨path,text⟩,row,read⟩ := List.mem_map.mp found
  unfold lowered at read
  cases parsed : files.moduleAt path text (some (sourceOrigin i)) with
  | error e => rw [parsed] at read; cases read
  | ok original =>
    rw [parsed] at read
    cases read
    exact ⟨_,_,original,row,parsed,rfl,rfl⟩

theorem bound (run : bindSources r deps inputs snapshot editor retain = .ok loaded) :
    loaded.editor = editor ∧ boundModules inputs loaded.files = .ok loaded.modules ∧
    ∃ files initial, inputs.bindBodies files (inputs.publish files) = .ok (loaded.files,initial) := by
  unfold bindSources at run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨files,_,run⟩ := bind_ok run
  obtain ⟨⟨next,initial⟩,bound_,run⟩ := bind_ok run
  obtain ⟨modules,read,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases run
  exact ⟨rfl,Vive.Core.Result.of_mapError read,files,initial,bound_⟩

end ViveProofs.Packages.Loader
