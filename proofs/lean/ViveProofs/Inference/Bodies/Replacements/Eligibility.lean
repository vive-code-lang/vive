-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Bounds
import ViveProofs.Inference.Bodies.Checking.Policy

/-! Eligible copyable positions fixed across the source
    families are available on entry. A missing
    result and its inputs obey the value policies. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)
open Checking (Plain Policies)
open Setup (Known)

def AnnotatedViews (work : Array Work) :=
  ∀ w ∈ work, Discovery.ViewHeader w.decl w.function →
    ∀ p ∈ w.function.params, p.mode = .view → p.type.isSome = true

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Covers plan work checker.problem)
variable (read : privateInputs (declarations work) checker.problem = .ok () z)
variable (_copy : Checking.Scalars env) (views : AnnotatedViews work)
variable (compatible : ∃ w, Family plan (specification work env ts) work w)
include prep form read compatible

private theorem supplies (req : Needs plan (specification work env ts) work a t)
    (value : Headers.slot (specification work env ts).plans a = some none → Discovery.Copyable env t) : Known z a t :=
  supplied_with prep form read compatible (proposal_of compatible req (fun k => .inl (value k)))
    (fun k => Bool.or_eq_true_iff.mpr (.inr ((Discovery.inferred_value env t).mpr (value k))))

include _copy views

theorem policies_with (distinct : Setup.Distinct work) (policy : Policies env work (Needs plan (specification work env ts) work)) : Policies env work (Known z) := by
  intro w present
  obtain ⟨t,result_,_,params_⟩ := policy w present
  have row : (specification work env ts).plans w.decl.name.text = some (Headers.source env w) := by
    simp [specification,Headers.planned,Headers.authored_name distinct.unique present]
  refine ⟨t,supplies prep form read compatible result_ (fun hole => (params_ (Checking.open_decl row hole)).1.1),?_,?_⟩
  · intro src i bound _ missing mode
    have h := views w present src w.function.params[i] (Array.getElem_mem bound) mode
    simp [missing] at h
  · intro inferred
    obtain ⟨result_,slots⟩ := params_ inferred
    refine ⟨result_,?_⟩
    intro i b
    obtain ⟨ty,hit,s⟩ := slots i b
    exact ⟨ty,supplies prep form read compatible hit (fun _ => s),s⟩

end ViveProofs.Inference.Bodies.Replacements
