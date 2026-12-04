-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! The enclosing result type supplies the expected type for a
    return expression. The generated constraints include those of
    every nested call in the expression. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def give (ret : Ty) (e : Expr) (site : Site) := expectType e ret >>= fun _ => returning e site

private def tail (e : Expr) (site : Site) : Solve Bool := do
  discard <| expression e (some (← fresh (some (←get).result)))
  returning e site

private theorem tail_eq : tail e site q = give q.result e site q := by
  simp [tail,give,expectType,discard_then,bind_assoc]
  rfl

theorem returned (e : Expr) (site : Site) (lead : Bool) (ready : Ready q) (plain : Ordinary q.env q.result) :
    ∃ z, Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ z = {q with store := z.store} ∧
      action (.ret site (some e)) lead q = give z.result e site z := by
  have start := Change.quiet ready (z := q) rfl rfl rfl
  cases e
  case call n args =>
    unfold action Elaboration.statement
    simp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,plain.2,Bool.not_false,↓reduceIte]
    cases hit : q.signatures[n.text]? with
    | none => exact ⟨q,start,fun _ h => h,rfl,tail_eq⟩
    | some f =>
      obtain ⟨v,z,eq,step,preserve,good⟩ := typeOf_stable ready f.result
      have no : v.any q.env.isOutcome = false := by cases v <;> first | rfl | exact (good _ rfl).2
      refine ⟨z,step,preserve,by cases eq; rfl,?_⟩
      simp only [EStateM.bind,eq,no,Bool.false_eq_true,↓reduceIte]
      exact tail_eq
  all_goals
    refine ⟨q,start,fun _ h => h,rfl,?_⟩
    simp [action,Elaboration.statement,give,returning,expectType,bind_assoc,discard_then,Stmt.site]
    rfl

theorem returns (form : Term allowed e) (start : Entry allowed q) :
    Tracks q (world q) (step (config q) (.ret site (some e))) (action (.ret site (some e)) lead) := by
  have run : Defines (unchanged Bool) q (world q) (terminal q.result (typing e q.path))
      (action (.ret site (some e)) lead q) := by
    obtain ⟨z,next,preserve,_,eq⟩ := returned e site lead start.context.ready start.result
    rw [eq]
    have ctx := start.after next
    have done := return_context (site := site) form.read.expected ctx.context ctx.result ctx.settled
    change Defines _ z (world z) (terminal z.result (typing e z.path)) (give z.result e site z) at done
    exact (done.congr (by simp [same_world next.same,next.same.result,next.same.path])).enter next preserve
  have kept := fixed_world start.context run
  exact kept.congr (by
    intro σ out ds
    obtain ⟨exit,w⟩ := out
    simp [fixed,terminal,ret_iff,typing,config,and_assoc,and_comm,and_left_comm])

end ViveProofs.Inference.Bodies.Blocks
