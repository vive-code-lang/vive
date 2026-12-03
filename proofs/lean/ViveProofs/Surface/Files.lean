-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load

/-! Admission of a captured module set or an individual brace file. -/
namespace ViveProofs.Surface

section Admission
open Vive

private theorem parallel_eq (files : Source.Files) (xs : Source.Texts) :
    (xs.map fun (p,t) => Task.spawn fun _ => files.moduleAt p t).mapM (·.get) =
      xs.mapM (fun (p,t) => files.moduleAt p t) := by
  induction xs with
  | nil => rfl
  | cons pt xs ih =>
    rcases pt with ⟨p,t⟩
    simp only [List.map_cons, List.mapM_cons, ih]
    rfl

/-- Reading modules in parallel preserves source order and the first failure. -/
theorem modules_eq (files : Source.Files) :
    files.modules = files.texts.mapM (fun (p,t) => files.moduleAt p t) := by
  unfold Source.Files.modules
  match files.texts with
  | [] => rfl
  | [(p,t)] => simp
  | (p,t)::u::us =>
    dsimp only
    rw [parallel_eq]
    simp only [List.mapM_cons]

private theorem bind_ok (r : Except String α) (f : α → Except String β) (b : β) :
    (r >>= f) = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [bind, Except.bind]

private theorem map_ok (f : α → Except String β) (xs : List α) (ys : List β) :
    xs.mapM f = .ok ys ↔ xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure, Except.pure]
  | cons x xs ih =>
    cases ys <;> simp [List.mapM_cons, bind_ok, pure, Except.pure, ih]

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
  simp [Compiler.fromFiles, Compiler.check, bind_ok, modules_iff, Admitted]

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
  simp [Compiler.fromSource, parsed, Compiler.check, bind_ok, BraceAdmitted]

end Admission

end ViveProofs.Surface

