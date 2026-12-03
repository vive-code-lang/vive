-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Ordered
import ViveProofs.Surface.Frontend

/-! VC-018. Which stage failed when the compiler rejected a captured
    source closure? The file loader starts independent module jobs.
    Both its first rejected input and the subsequent stages are
    determined by source order. -/
namespace ViveProofs.Diagnostics
open Vive.Core

def moduleCheck (files : Vive.Source.Files) (pair : String × String) :=
  files.moduleAt pair.1 pair.2

theorem modules_error_iff (files : Vive.Source.Files) :
    files.modules = .error message ↔ ∃ i, FirstError (moduleCheck files) files.texts i message := by
  rw [Surface.modules_eq]
  exact list_error_iff _ _ _

inductive Stage where
  | module (index : Nat)
  | declarations
  | configure
  | admit

/-- Evidence of which stage produced the message, including successful
    outputs of all preceding stages. A module rejection gives its index
    in the captured files and successful checks for the preceding files. -/
inductive Rejected (files : Vive.Source.Files) (configure : Program → Result Program) : Stage → String → Prop where
  | module (first : FirstError (moduleCheck files) files.texts i msg) : Rejected files configure (.module i) msg
  | declarations (read : Surface.OrderedModules files modules) (bad : Vive.Frontend.declarations modules = .error msg) :
      Rejected files configure .declarations msg
  | configure (read : Surface.OrderedModules files modules) (decls : Vive.Frontend.declarations modules = .ok d)
      (bad : configure d.program = .error msg) : Rejected files configure .configure msg
  | admit (read : Surface.OrderedModules files modules) (decls : Vive.Frontend.declarations modules = .ok d)
      (program : configure d.program = .ok p) (bad : Vive.Core.check p = .error msg) :
      Rejected files configure .admit msg

/-- The production loader returns each stage's message verbatim. -/
theorem fromFiles_error_iff (files : Vive.Source.Files) (configure : Program → Result Program) :
    Vive.Compiler.fromFiles files configure = .error msg ↔ ∃ stage, Rejected files configure stage msg := by
  unfold Vive.Compiler.fromFiles Vive.Compiler.check
  constructor
  · intro issued
    cases read : files.modules with
    | error e =>
      simp [read,bind,Except.bind] at issued
      obtain ⟨i,first⟩ := (modules_error_iff files).mp (by rwa [issued] at read)
      exact ⟨_,.module first⟩
    | ok modules =>
      have parsed := (Surface.modules_iff files modules).mp read
      simp only [read,bind,Except.bind] at issued
      cases assembled : Vive.Frontend.declarations modules with
      | error e =>
        simp [assembled] at issued
        exact ⟨_,.declarations parsed (by rwa [issued] at assembled)⟩
      | ok d =>
        cases ready : configure d.program with
        | error e =>
          simp [assembled,ready] at issued
          exact ⟨_,.configure parsed assembled (by rwa [issued] at ready)⟩
        | ok p =>
          simp only [assembled,ready] at issued
          exact ⟨_,.admit parsed assembled ready issued⟩
  · rintro ⟨stage,h⟩
    cases h with
    | module first => simp [(modules_error_iff files).mpr ⟨_,first⟩,bind,Except.bind]
    | declarations read bad => simp [(Surface.modules_iff files _).mpr read,bad,bind,Except.bind]
    | configure read decls bad => simp [(Surface.modules_iff files _).mpr read,decls,bad,bind,Except.bind]
    | admit read decls program bad => simp [(Surface.modules_iff files _).mpr read,decls,program,bad,bind,Except.bind]

theorem Rejected.unique {configure : Program → Result Program} (left : Rejected files configure s x) (right : Rejected files configure t y) :
    s = t ∧ x = y := by
  have msg := Except.error.inj (((fromFiles_error_iff files configure).mpr ⟨s,left⟩).symm.trans
    ((fromFiles_error_iff files configure).mpr ⟨t,right⟩))
  refine ⟨?_,msg⟩
  cases left <;> cases right <;> try rfl
  case module.module _ first _ second => exact congrArg Stage.module (first.unique second).1
  all_goals try have failed := (modules_error_iff files).mpr ⟨_,by assumption⟩
  all_goals simp_all [←Surface.modules_iff]

end ViveProofs.Diagnostics
