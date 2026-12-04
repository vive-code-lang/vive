-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Adapter

/-! Every report of the actual private worklist agrees
    with every typing of the source under its written
    declarations. For scalar positions the converse
    holds whenever the source has a typing. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (discover)
open Headers (specification declarations)
open Declarations (Proposal Compatible Conservative)
open Setup (Known)
open Discovery (Report)

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Checking.Plain (specification work env ts) work r)
include prep form

theorem report (ref : Headers.reference checker.problem a = some i)
    (seen : Report (discover checker.problem (declarations work)) i t) :
    Declarations.Required (specification work env ts) work a t :=
  (required prep ref).mp (justified (input prep) rfl (catalog prep form) ((Headers.prepared prep).catalog.slot_bound ref) seen)

theorem scalar_iff (compatible : Compatible (specification work env ts) work) (scalar : env.isScalar t)
    (ref : Headers.reference checker.problem a = some i) :
    Report (discover checker.problem (declarations work)) i t ↔ Declarations.Required (specification work env ts) work a t := by
  refine ⟨report prep form ref,?_⟩
  intro req
  obtain ⟨ρ,model⟩ := compatible
  obtain ⟨σ,fit,_⟩ := realizes prep model
  have e : (PrivateInputs.context checker.problem).types = env := (Headers.prepared prep).env
  exact scalar_report (input prep) rfl (catalog prep form) ⟨σ,fit⟩ (e.symm ▸ scalar) ((required prep ref).mpr req)

variable (read : privateInputs (declarations work) checker.problem = .ok () z)
include read

theorem conservative : Conservative (specification work env ts) work (Known z) := by
  have cat := (Headers.prepared prep).catalog
  have ins := Setup.installation cat read
  refine ⟨fun _ _ d => Setup.annotated prep ins d,?_⟩
  intro a t found
  obtain ⟨i,ref,val⟩ := Option.bind_eq_some.mp found
  rw [ins.ref] at ref
  have pos : Headers.slot (specification work env ts).plans a = some (Headers.raw checker.problem.store i) := by
    rw [←Headers.prepared_schema prep]
    exact (Headers.reference_iff ..).mpr ⟨i,ref,rfl⟩
  rcases (cat.frame.obtains (cat.slot_bound ref)).mp ⟨z,read,val⟩ with w|⟨v,p,seen⟩
  · exact .inl (by rw [pos,w])
  · refine .inr ⟨by rw [pos,v],?_,report prep form ref seen⟩
    rw [←Headers.prepared_schema prep]
    exact (Headers.allowed_iff cat ref v).mp p

theorem supplied (compatible : Compatible (specification work env ts) work)
    (prop : Proposal (specification work env ts) work a t)
    (scalar : Headers.slot (specification work env ts).plans a = some none → env.isScalar t) : Known z a t := by
  have cat := (Headers.prepared prep).catalog
  have ins := Setup.installation cat read
  rcases prop with w|⟨v,p,h⟩
  · exact Setup.annotated prep ins w
  have s := scalar v
  rw [←Headers.prepared_schema prep] at v p
  obtain ⟨i,ref,hole⟩ := (Headers.reference_iff ..).mp v
  have permit := (Headers.allowed_iff cat ref hole).mpr p
  have report_ := (scalar_iff prep form compatible s ref).mpr h
  have known_ := (cat.frame.obtains (cat.slot_bound ref)).mpr (.inr ⟨hole,permit,report_⟩)
  unfold Known Headers.readPosition
  rw [ins.ref,ref]
  simpa [Discovery.Obtains,read] using known_

theorem installed_scalar (compatible : Compatible (specification work env ts) work) (s : env.isScalar t) :
    Known z a t ↔ Proposal (specification work env ts) work a t :=
  ⟨(conservative prep form read).justified a t,fun p => supplied prep form read compatible p (fun _ => s)⟩

end ViveProofs.Inference.Bodies.Replacements
