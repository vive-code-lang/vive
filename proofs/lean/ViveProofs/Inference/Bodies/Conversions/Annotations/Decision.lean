-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Annotations.Models
import ViveProofs.Inference.Bodies.Occurrences.Rows.Publication
import ViveProofs.Inference.Bodies.Finalization.Program

/-! The lexical rule for successful full elaboration
    combines preparation and the selected joint solve
    with constant-admissible, unique source reports. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification)
open Finalization (Monomorphic plan)
open Effects (bodyView)
open Occurrences.Rows (Rules)
open Checking (Scalars)
open Replacements (AnnotatedViews)

abbrev Chosen (s : Schema) (ws : Array Work) := (rules s ws).Chosen
abbrev Complete (s : Schema) (ws : Array Work) := (rules s ws).Complete ws
abbrev Delivered (s : Schema) (ws : Array Work) := (rules s ws).Delivered ws

theorem complete_iff (p : DiscoveryRules.Plain (specification ws env ts) ws) (run : Setup.Computes ws env ext ts rows q) :
    Complete (specification ws env ts) ws ↔ Finalization.Enough q rows :=
  Rules.complete_iff (model_iff p run).env (reports p run)

def Accepts (s : Schema) (ws : Array Work) (ext : Std.HashSet String) := DiscoveryRules.Accepts s ws ext ∧ Complete s ws

def Profile (units : Array Inference.Templates.Input) (env : TypeEnv) :=
  Monomorphic units ∧ DiscoveryRules.Profile (plan units env) (workList units)

theorem prepare_iff (p : Profile src env) (scalar : Scalars env) (views : AnnotatedViews (workList src)) :
    (∃ out, checkPrepared src env ext pub = .ok out) ↔ Accepts (plan src env) (workList src) ext := by
  have form := p.2.from_units
  rw [Finalization.program_from p.1 (fun h => (DiscoveryRules.produces form h).empty)]
  constructor
  · rintro ⟨rows,q,run,end_⟩
    exact ⟨DiscoveryRules.sound form run,(complete_iff form run).mpr end_⟩
  · rintro ⟨h,ready⟩
    obtain ⟨rows,q,run⟩ := (DiscoveryRules.decision form scalar views).mpr h
    exact ⟨rows,q,run,(complete_iff form run).mp ready⟩

theorem program_iff (ok : Elaboration.environment src imports = .ok env) (p : Profile src env) (scalar : Scalars env)
    (views : AnnotatedViews (workList src)) :
    (∃ out, checkProgram src imports = .ok out) ↔ Accepts (plan src env) (workList src) {} := by
  unfold checkProgram
  rw [ok]
  exact prepare_iff (pub := {}) p scalar views

theorem check_iff (ok : Elaboration.environment #[(file,unit_)] imports = .ok env)
    (p : Profile #[(file,unit_)] env) (scalar : Scalars env) (views : AnnotatedViews (workList #[(file,unit_)])) :
    (∃ out, Elaboration.check file unit_ imports = .ok out) ↔ Accepts (plan #[(file,unit_)] env) (workList #[(file,unit_)]) {} :=
  program_iff ok p scalar views

end ViveProofs.Inference.Bodies.Conversions.Annotations
