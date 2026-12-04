-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Reports
import ViveProofs.Inference.Bodies.Replacements.Eligibility

/-! When a private procedure needs a scalar result and
    scalar parameters, the deferred worklist supplies
    every required position from its source contract. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)
open Checking (Plain Policies)
open Setup (Known)

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Plain (specification work env ts) work r)
variable (read : privateInputs (declarations work) checker.problem = .ok () z)
variable (copy : Checking.Scalars env) (views : AnnotatedViews work)
variable (compatible : Declarations.Compatible (specification work env ts) work)
include prep form read copy views compatible

theorem policies (policy : Checking.Contracts (specification work env ts) work) : Policies env work (Known z) := by
  apply policies_with prep (covers prep form) read copy views (compatible_iff.mpr compatible) form.1.distinct
  rw [needs]; exact policy

theorem profile (policy : Checking.Contracts (specification work env ts) work) :
    Setup.Profile (specification work env ts) work (Known z) :=
  ⟨form.1.distinct,Checking.ordinary prep form read,policies prep form read copy views compatible policy,
    form.1.bodies (conservative prep form read).written⟩

end ViveProofs.Inference.Bodies.Replacements
