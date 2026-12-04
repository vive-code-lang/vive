-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Reports
import ViveProofs.Inference.Bodies.Checking.Policy

/-! When a private procedure needs a scalar result and
    scalar parameters, the deferred worklist supplies
    every required position from its source contract. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)
open Checking (Plain Policies)
open Setup (Known)

def AnnotatedViews (work : Array Work) :=
  ∀ w ∈ work, Discovery.ViewHeader w.decl w.function →
    ∀ p ∈ w.function.params, p.mode = .view → p.type.isSome = true

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Plain (specification work env ts) work r)
variable (read : privateInputs (declarations work) checker.problem = .ok () z)
variable (copy : Checking.Scalars env) (views : AnnotatedViews work)
variable (compatible : Declarations.Compatible (specification work env ts) work)
include prep form read copy compatible

private theorem supplies (req : Declarations.Required (specification work env ts) work a t)
    (scalar : Headers.slot (specification work env ts).plans a = some none → env.isScalar t) : Known z a t :=
  supplied prep form read compatible (Checking.proposal compatible req (fun k => .inl (copy t (scalar k)))) scalar

include views

theorem policies (policy : Checking.Contracts (specification work env ts) work) : Policies env work (Known z) := by
  intro w present
  obtain ⟨t,result_,_,params_⟩ := policy w present
  have plan : (specification work env ts).plans w.decl.name.text = some (Headers.source env w) := by
    simp [specification,Headers.planned,Headers.authored_name form.1.distinct.unique present]
  refine ⟨t,supplies prep form read copy compatible result_ (fun hole => (params_ (Checking.open_decl plan hole)).1),?_,?_⟩
  · intro src i bound _ missing mode
    have h := views w present src w.function.params[i] (Array.getElem_mem bound) mode
    simp [missing] at h
  · intro inferred
    obtain ⟨result_,slots⟩ := params_ inferred
    refine ⟨result_,?_⟩
    intro i b
    obtain ⟨ty,hit,s⟩ := slots i b
    exact ⟨ty,supplies prep form read copy compatible hit (fun _ => s),s⟩

theorem profile (policy : Checking.Contracts (specification work env ts) work) :
    Setup.Profile (specification work env ts) work (Known z) :=
  ⟨form.1.distinct,Checking.ordinary prep form read,policies prep form read copy views compatible policy,
    form.1.bodies (conservative prep form read).written⟩

end ViveProofs.Inference.Bodies.Replacements
