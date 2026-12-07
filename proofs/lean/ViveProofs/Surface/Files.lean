-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import Vive.Compiler.Load

/-! Admission of a captured module set or an individual brace file. -/
namespace ViveProofs.Surface

section Admission
open Vive

/-- Each task carries the original path and source and supplies exactly
    its translation, including an error, in declaration order. -/
theorem moduleTasks_eq (files : Source.Files) (origin : Option (String → String)) :
    (files.moduleTasks origin).map (fun row => (row.1,row.2.get)) =
      files.texts.map (fun src => (src,files.moduleAt src.1 src.2 origin)) := by
  unfold Source.Files.moduleTasks
  cases files.texts <;> simp only [List.map_nil,List.map_cons,List.map_map,Function.comp_def] <;> rfl

private theorem sequence (xs : List α) (f : α → β × Except String γ) :
    (xs.map f).mapM (·.2) = xs.mapM fun x => (f x).2 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.mapM_cons,ih]

/-- Reading modules in parallel preserves source order and the first failure. -/
theorem modules_eq (files : Source.Files) :
    files.modules = files.texts.mapM (fun (p,t) => files.moduleAt p t) := by
  have sources := moduleTasks_eq files none
  have results := congrArg (List.mapM fun row => row.2) sources
  simpa only [Source.Files.modules,sequence] using results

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

