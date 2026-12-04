-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Rigid.Source
import ViveProofs.Inference.Bodies.Conversions.Groups.Procedure
import ViveProofs.Inference.Bodies.Occurrences.Rows.Infer

/-! In the rigid checker the prepared state has empty
    locals and discharges the domain-call and ordinary
    type assumptions of lexical constraint generation. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open Conversions (targets)
open Conversions.Groups (effective ruleOf)
open Occurrences.Rows (Named)

variable {checker : BodyChecker} {w : Work} {t : NumericTemplate} {a : Ty}
variable (prep : prepare #[w] {} {} = .ok checker)
include prep

theorem env : (init checker a).env = {} := (Headers.prepared prep).env
theorem fresh : FreshBody checker.problem := by
  have h := (Headers.prepared prep).same
  exact ⟨congrArg Problem.binder? h,congrArg Problem.needs h,congrArg Problem.constraints h,congrArg Problem.defaults h⟩

theorem named : Named (init checker a) w := by
  change Named checker.problem w
  exact Occurrences.Rows.prepared prep (by simp [Headers.UniqueNames]) (by simp)

variable (el : Explicit w t a)
include el

theorem ordinary_entry : Inference.Ready (init checker a) := by
  have ty := env (a := a) prep
  have scopes : (init checker a).locals = {} := (Setup.blank prep).1
  refine ⟨(Headers.prepared prep).catalog.frame.valid,ty.symm ▸ ordinary _,?_,by simp [scopes]⟩
  intro i ty_ hit
  exact ty.symm ▸ anchors prep el hit

theorem entrance : Conversions.Groups.Entry (heads a) (init checker a) := by
  have no : (init checker a).pending = {} := congrArg Problem.pending (Headers.prepared prep).same
  refine ⟨⟨⟨ordinary_entry prep el,(Headers.prepared prep).catalog.headers,?_⟩,?_⟩,by simp [no]⟩
  · intro _ ⟨yes,no⟩
    change destinations a _ = some a at yes
    change destinations a _ = none at no
    rw [yes] at no
    cases no
  · intro n ty ok hit
    change destinations a n = some a at ok
    change destinations a n = some ty at hit
    have eq := Option.some.inj (ok.symm.trans hit)
    subst ty
    have select : ({} : TypeEnv).asType n.text = a := by
      unfold destinations targets at ok
      dsimp only at ok
      split at ok
      · exact Option.some.inj ok
      · cases ok
    have is : ({} : TypeEnv).isRecord a = false := by cases a <;> simp [TypeEnv.isRecord]
    have has : (init checker a).binder? = some a := rfl
    simpa [Conversions.Selectable,Calls.Named,Calls.Scope.numeric,scope,env prep,has,select,is] using el.binder

theorem supported (form : Form a w) : Group.Supported (heads a).allowed (init checker a) w := by
  obtain ⟨sig,h⟩ := entry prep el
  exact ⟨⟨sig,_,h⟩,by rw [env prep]; exact form⟩

omit prep el in
def policy (w : Work) (a : Ty) := ruleOf (Conversions.Groups.Procedure (destinations a) {} (some a)) w

theorem generates (form : Form a w) :
    let q := init checker a
    Conversions.Describes (ignored Inferred) q (world q) (policy w a) (infer w q) .group := by
  have made := Conversions.Groups.procedure (entrance prep el) (supported prep el form)
  unfold effective at made
  rw [env prep] at made
  exact made

theorem suggests :
    let q := init checker a
    Conversions.possible (Inference.Alternatives q (world q)) (policy w a) = suggestions w t a := by
  dsimp only
  funext hs
  apply propext
  constructor
  · rintro ⟨_,⟨⟩,ds,⟨σ,m,rfl⟩,typed⟩
    rw [visible prep el m] at typed
    exact ⟨ds,typed⟩
  · rintro ⟨ds,valid⟩
    obtain ⟨σ,m⟩ := Finalization.inhabited checker.problem
    exact ⟨_,(),ds,⟨σ,m,visible prep el m⟩,valid⟩

end ViveProofs.Inference.Bodies.Rigid
