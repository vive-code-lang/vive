-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Selection
import ViveProofs.Inference.Bodies.Finalization.Program
import ViveProofs.Inference.Bodies.Replacements.Order

/-! The source acceptance rule for a monomorphic program
    includes legal headers, a principal lexical typing,
    and one constant-admissible report per procedure.
    It mentions only the resolved input declarations. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification)
open Finalization (Profile plan)
open Setup (Computes)
open Checking (Plain Scalars)

def Accepts (s : Headers.Schema) (ws : Array Work) (ext : Std.HashSet String) :=
  Checking.Accepts s ws ext ∧ Complete s ws

def ViewInputs (ws : Array Work) (writes : Bool) := writes → Replacements.AnnotatedViews ws

theorem solved (h : Plain (specification ws env ts) ws r) (scalar : Scalars env) (views : ViewInputs ws r) :
    (∃ rows out, Computes ws env ext ts rows out) ↔ Checking.Accepts (specification ws env ts) ws ext := by
  cases r with
  | false => exact Checking.decision h scalar
  | true => exact Replacements.decision h scalar (views rfl)

theorem prepare_iff (form : Finalization.Profile src env r) (scalar : Scalars env) (views : ViewInputs (workList src) r) :
    (∃ out, checkPrepared src env ext pub = .ok out) ↔ Accepts (plan src env) (workList src) ext := by
  rw [Finalization.program_iff form]
  constructor
  · rintro ⟨rows,q,solve,complete_⟩
    exact ⟨Checking.sound form.2.plain solve,(complete_iff form.2.plain solve).mpr complete_⟩
  · rintro ⟨h,ready_⟩
    obtain ⟨rows,q,solve⟩ := (solved form.2.plain scalar views).mpr h
    exact ⟨rows,q,solve,(complete_iff form.2.plain solve).mp ready_⟩

theorem program_iff (run : Elaboration.environment src imports = .ok env)
    (form : Finalization.Profile src env r) (scalar : Scalars env) (views : ViewInputs (workList src) r) :
    (∃ out, checkProgram src imports = .ok out) ↔ Accepts (plan src env) (workList src) {} := by
  unfold checkProgram
  rw [run]
  exact prepare_iff (pub := {}) form scalar views

theorem check_iff (run : Elaboration.environment #[(file,unit_)] imports = .ok env)
    (form : Finalization.Profile #[(file,unit_)] env r) (scalar : Scalars env) (views : ViewInputs (workList #[(file,unit_)]) r) :
    (∃ out, Elaboration.check file unit_ imports = .ok out) ↔ Accepts (plan #[(file,unit_)] env) (workList #[(file,unit_)]) {} :=
  program_iff run form scalar views

end ViveProofs.Inference.Bodies.Occurrences.Rows
