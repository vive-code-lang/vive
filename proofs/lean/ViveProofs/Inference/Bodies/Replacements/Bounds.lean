-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Family

/-! For any covered call selection the private worklist
    preserves every raw typing. It reports precisely
    the common copyable positions of a nonempty family. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (discover)
open Headers (specification declarations)
open Setup (Known)
open Discovery (Report)

def Proposed (plan : Conversions.Heads) (s : Headers.Schema) (work : Array Work) :=
  Headers.AnswerWith s (declarations work) (Needs plan s work)

structure Bounds (plan : Conversions.Heads) (s : Headers.Schema) (work : Array Work) (answer : Setup.Answer) : Prop where
  written : Output.Includes s answer
  justified : ∀ a t, answer a t → Proposed plan s work a t

theorem proposal_of (base : ∃ w, Family plan s work w) (h : Needs plan s work a t)
    (permit : Headers.slot s.plans a = some none → Headers.Allowed s (declarations work) a t) : Proposed plan s work a t := by
  obtain ⟨_,⟨ρ,m,rfl⟩,typing_⟩ := base
  have read := h _ ⟨⟨ρ,m,rfl⟩,typing_⟩
  rw [Output.slot] at read
  obtain ⟨ann,slot,eq⟩ := Option.map_eq_some.mp read
  cases ann with
  | none => exact .inr ⟨slot,permit slot,h⟩
  | some ty => exact .inl ((m a ty slot).symm.trans eq ▸ slot)

theorem Bounds.permits (b : Bounds plan s work ans) (wrote : Family plan s work w) : Setup.Environments s ans w := by
  obtain ⟨⟨ρ,valid_,rfl⟩,rest⟩ := wrote
  have typed : Family plan s work (Setup.incoming s.plans ρ) := ⟨⟨ρ,valid_,rfl⟩,rest⟩
  refine ⟨ρ,fun a t fact => ?_,rfl⟩
  rcases b.justified a t fact with d|⟨pos,_,req⟩
  · exact valid_ a t d
  simpa [Output.slot,pos] using req _ typed

theorem Bounds.retains (b : Bounds plan s work ans) (wrote : Setup.Environments s ans w) :
    Setup.Environments s (Setup.Declared s) w :=
  let ⟨ρ,valid_,eq⟩ := wrote
  ⟨ρ,Output.respects b.written valid_,eq⟩

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Covers plan work checker.problem)
include prep form

theorem reports (ref : Headers.reference checker.problem a = some i)
    (seen : Report (discover checker.problem (declarations work)) i t) :
    Needs plan (specification work env ts) work a t :=
  (needed prep ref).mp (justified form.input rfl form.catalog ((Headers.prepared prep).catalog.slot_bound ref) seen)

theorem value_with (compatible : ∃ w, Family plan (specification work env ts) work w) (anchor : PrivateInputs.valueAnchor env t)
    (ref : Headers.reference checker.problem a = some i) :
    Report (discover checker.problem (declarations work)) i t ↔ Needs plan (specification work env ts) work a t := by
  refine ⟨reports prep form ref,?_⟩
  intro req
  obtain ⟨w,model⟩ := compatible
  obtain ⟨σ,fit,_⟩ := (family prep).mp model
  have e : (PrivateInputs.context checker.problem).types = env := (Headers.prepared prep).env
  exact value_report form.input rfl form.catalog ⟨σ,fit⟩ (e.symm ▸ anchor) ((needed prep ref).mpr req)

theorem scalar_with (compatible : ∃ w, Family plan (specification work env ts) work w) (scalar : env.isScalar t)
    (ref : Headers.reference checker.problem a = some i) :
    Report (discover checker.problem (declarations work)) i t ↔ Needs plan (specification work env ts) work a t :=
  value_with prep form compatible (Bool.or_eq_true_iff.mpr (.inl scalar)) ref

variable (read : privateInputs (declarations work) checker.problem = .ok () z)
include read

theorem bounded : Bounds plan (specification work env ts) work (Known z) := by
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
  · refine .inr ⟨by rw [pos,v],?_,reports prep form ref seen⟩
    rw [←Headers.prepared_schema prep]
    exact (Headers.allowed_iff cat ref v).mp p

theorem supplied_with (compatible : ∃ w, Family plan (specification work env ts) work w)
    (prop : Proposed plan (specification work env ts) work a t)
    (anchor : Headers.slot (specification work env ts).plans a = some none → PrivateInputs.valueAnchor env t) : Known z a t := by
  have cat := (Headers.prepared prep).catalog
  have ins := Setup.installation cat read
  rcases prop with w|⟨v,p,h⟩
  · exact Setup.annotated prep ins w
  have s := anchor v
  rw [←Headers.prepared_schema prep] at v p
  obtain ⟨i,ref,hole⟩ := (Headers.reference_iff ..).mp v
  have permit := (Headers.allowed_iff cat ref hole).mpr p
  have report_ := (value_with prep form compatible s ref).mpr h
  have known_ := (cat.frame.obtains (cat.slot_bound ref)).mpr (.inr ⟨hole,permit,report_⟩)
  unfold Known Headers.readPosition
  rw [ins.ref,ref]
  simpa [Discovery.Obtains,read] using known_

theorem installed_with (compatible : ∃ w, Family plan (specification work env ts) work w) (s : env.isScalar t) :
    Known z a t ↔ Proposed plan (specification work env ts) work a t :=
  ⟨(bounded prep form read).justified a t,fun p => supplied_with prep form read compatible p (fun _ => Bool.or_eq_true_iff.mpr (.inl s))⟩

end ViveProofs.Inference.Bodies.Replacements
