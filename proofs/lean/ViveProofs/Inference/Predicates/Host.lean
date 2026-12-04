-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Context

/-! A host lookup in the ordinary type profile has no host
    subject. Its optional type read preserves the solver
    models, including compression of a known local cell. -/
namespace ViveProofs.Inference.Predicates
open Vive.Surface Vive.Surface.Elaboration Unification

theorem nonhost (ready : Ready q) (e : Expr) :
    ∃ z, hostPath e q = .ok none z ∧ Change q z [] ∧ ∀ σ, Model q.store σ → Model z.store σ := by
  have skip : Change q q [] := Change.quiet ready rfl rfl rfl
  unfold hostPath
  simp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
  split
  · exact ⟨q,rfl,skip,fun _ m => m⟩
  split
  next t _ =>
    cases loc : q.locals[t.text]? with
    | none => exact ⟨q,rfl,skip,fun _ m => m⟩
    | some l =>
      obtain ⟨o,z,read,step,keep,plain⟩ := typeOf_stable ready l.var
      refine ⟨z,?_,step,keep⟩
      simp only [EStateM.bind,pure,EStateM.pure,read]
      cases o with
      | none => rfl
      | some ty => obtain ⟨n,rfl⟩ := (plain ty rfl).1; rfl
  next => exact ⟨q,rfl,skip,fun _ m => m⟩

end ViveProofs.Inference.Predicates
