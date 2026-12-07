-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Diagnostics.Ordered
import Vive.Compiler.Load

/-! Admission of a captured module set or an individual brace file. -/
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

private theorem map_ok (f : α → Except String β) (xs : List α) (ys : List β) :
    xs.mapM f = .ok ys ↔ xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure, Except.pure]
  | cons x xs ih =>
    cases ys <;> simp [List.mapM_cons, except_bind_ok_iff, pure, Except.pure, ih]

/-- Every path and its captured text resolve to the module at that position. -/
def OrderedModules (files : Source.Files) (modules : List Source.Module) : Prop :=
  files.texts.map (fun (p,t) => files.moduleAt p t) = modules.map Except.ok

theorem modules_iff (files : Source.Files) (modules : List Source.Module) :
    files.modules = .ok modules ↔ OrderedModules files modules := by
  rw [modules_eq]
  apply map_ok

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

/-- The pure reader parses the single document and checks its lowered module. -/
def BraceAdmitted (text : String) (input : Core.Checked) : Prop :=
  ∃ parsed front linked decls,
    Vive.Surface.parseModule "<source>" text = .ok parsed ∧
    Vive.Surface.Frontend.admit (Vive.Surface.ModuleGraph.single "<source>" text parsed) = .ok front ∧
    front.lowerLinked = .ok linked ∧
    Vive.Frontend.declarations [linked.unit] = .ok decls ∧ Core.check decls.program = .ok input

theorem admitBrace_iff (text : String) (input : Core.Checked)
    (brace : Source.isSurface text = true) (framed : Vive.Surface.Frame.isModule text = false) :
    Compiler.fromSource text = .ok input ↔ BraceAdmitted text input := by
  have parsed : Source.parse text = (do
      let parsed ← Vive.Surface.parseModule "<source>" text
      let linked ← (do
        let front ← Vive.Surface.Frontend.admit (Vive.Surface.ModuleGraph.single "<source>" text parsed)
        front.lowerLinked)
      return linked.unit) := by
    simp only [Source.parse, brace, framed, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    rfl
  simp [Compiler.fromSource, parsed, Compiler.check, except_bind_ok_iff, BraceAdmitted]

end Admission

end ViveProofs.Surface

