-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Diagnostics.Ordered
import Vive.Compiler.Check
import Vive.Core.Result.Lists

/-! Admission of a captured module set or standalone text. -/
namespace ViveProofs.Surface

section Admission
open Vive

/-- The collector receives every original path, source and translation
    in declaration order, including any error at that position. -/
theorem mapModules_eq (files : Source.Files) (origin : Option (String → String))
    (collect : String × String → Except String Source.Module → Except String α) :
    files.mapModules origin collect =
      files.texts.mapM (fun src => collect src (files.moduleAt src.1 src.2 origin)) := by
  unfold Source.Files.mapModules
  rw [ViveProofs.Diagnostics.orderedMap_eq, Array.mapM_eq_mapM_toList]
  simp

/-- Reading modules in parallel preserves source order and the first failure. -/
theorem modules_eq (files : Source.Files) :
    files.modules = files.texts.mapM (fun (p,t) => files.moduleAt p t) := by
  rw [Source.Files.modules,mapModules_eq]

/-- Every path and its captured text resolve to the module at that position. -/
def OrderedModules (files : Source.Files) (modules : List Source.Module) : Prop :=
  files.texts.map (fun (p,t) => files.moduleAt p t) = modules.map Except.ok

theorem modules_iff (files : Source.Files) (modules : List Source.Module) :
    files.modules = .ok modules ↔ OrderedModules files modules := by
  rw [modules_eq]
  apply Core.Result.mapM_ok_iff

/-- The configured program comes from declarations of these modules. -/
def Admitted (files : Source.Files) (configure : Core.Program → Core.Result Core.Program)
    (input : Core.Checked) : Prop :=
  ∃ modules decls program, OrderedModules files modules ∧
    Vive.Frontend.declarations modules = .ok decls ∧
    configure decls.program = .ok program ∧ Core.check program = .ok input

theorem admit_iff (files : Source.Files) (configure : Core.Program → Core.Result Core.Program)
    (input : Core.Checked) :
    Compiler.fromFiles files configure = .ok input ↔ Admitted files configure input := by
  simp [Compiler.fromFiles, Compiler.check, except_bind_ok_iff, modules_iff, Admitted]

/-- Standalone source passes through the same physical declaration and body reader. -/
theorem admitSource_iff (text : String) (input : Core.Checked) :
    Compiler.fromSource text = .ok input ↔
      ∃ parsed decls, Source.parseCore text = .ok parsed ∧
        Vive.Frontend.declarations [parsed] = .ok decls ∧ Core.check decls.program = .ok input := by
  simp [Compiler.fromSource, Source.parse, Compiler.check, except_bind_ok_iff]

end Admission

end ViveProofs.Surface

