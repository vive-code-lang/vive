-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Update
import ViveProofs.Inference.Origins.Tokens.Expression

/-! Parsing a block preserves the spelling and coordinates of every variable token across its operands and nested scopes. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser ViveProofs.Parser.Commands

def AlternativeBody (ts : Array Token) (arm : StmtArm) := Names ts arm.2.1 ∧ Body ts arm.2.2

private theorem Term.returnAt (v : Term ts e) (site) : Action ts (e.returnAt site) := by
  induction site, e using Expr.returnAt.induct
  · rw [Expr.returnAt.eq_1]
    cases v with
    | matchValue cond _ arms =>
      simp at arms
      exact .branch cond (by simp_all) (by simp_all)
  · rw [Expr.returnAt.eq_2] <;> try assumption
    exact .ret v

private theorem returned_body (r : Reader p) : Branch AlternativeBody (ReturnedBody p) := by
  rintro _ _ _ _ _ _ ⟨_,_,expr,_,rfl,rfl⟩ _ names ctx
  obtain ⟨v,value⟩ := r.term expr ctx
  exact ⟨v.step.next (remembered ..),names,Items.nil.push (value.returnAt _)⟩

private theorem branch_body (r : Reader p) : Branch AlternativeBody (BranchBody p) := by
  rintro _ _ _ _ _ _ (⟨_,_,body,rfl⟩ | ⟨_,_,st,rfl⟩) _ names ctx
  · obtain ⟨v,valid⟩ := r.body body ctx
    exact ⟨v,names,valid⟩
  · obtain ⟨v,valid⟩ := r.stmt st ctx
    exact ⟨v,names,Items.nil.push valid⟩

private theorem match_stmt (r : Reader p) (arm : Branch AlternativeBody body) : Emits Action (Matched p body) := by
  rintro _ _ _ ⟨_,_,_,expr,rows,rfl⟩ _ ctx
  obtain ⟨next,x⟩ := r.term expr ctx.step
  obtain ⟨end_,cases_⟩ := arms arm rows next
  exact ⟨end_,.matchValue x (fun _ m => (cases_ _ m).1) (fun _ m => (cases_ _ m).2)⟩

private theorem returned (r : Reader p) : Emits Action (Returned p head) := by
  intro _ _ _ h _ ctx
  cases h with
  | value _ rhs _ =>
    obtain ⟨v,value⟩ := r.term rhs ctx
    exact ⟨v.step,value.returnAt _⟩
  | matched _ val _ =>
    obtain ⟨v,valid⟩ := match_stmt r (returned_body r) val ctx
    exact ⟨v.step,valid⟩

private theorem ret (r : Reader p) : Emits Action (Return p) := by
  intro _ _ _ h _ ctx
  cases h with
  | bare => exact ⟨ctx.step.step,.bare⟩
  | result _ read => exact returned r read ctx.step

private theorem alternative (r : Reader p) : Emits Body (Alternative p) := by
  intro _ _ _ h _ ctx
  cases h with
  | none => exact ⟨ctx,Items.nil⟩
  | next _ _ cmd =>
    obtain ⟨v,valid⟩ := r.stmt cmd ctx.step
    exact ⟨v,Items.nil.push valid⟩
  | braced _ _ body => exact r.body body ctx.step

private theorem conditional (r : Reader p) : Emits Action (Conditional p) := by
  rintro _ _ _ ⟨_,_,test,_,_,yes,_,no,rfl⟩ _ ctx
  obtain ⟨u,e⟩ := r.term test ctx.step
  obtain ⟨v,a⟩ := r.body yes u
  obtain ⟨w,b⟩ := alternative r no v
  exact ⟨w,.branch e a b⟩

private theorem while_ (r : Reader p) : Emits Action (While p) := by
  rintro _ _ _ ⟨_,_,cond,_,body,rfl⟩ _ ctx
  obtain ⟨u,term⟩ := r.term cond ctx.step
  obtain ⟨v,valid⟩ := r.body body u
  exact ⟨v,.loop term valid⟩

private theorem counted (r : Reader p) : Emits Action (Count p) := by
  rintro _ _ _ ⟨name,_,_,_,_,val,_,body,rfl⟩ _ ctx
  obtain ⟨u,e⟩ := r.term val (ctx.step.step.step.next (afterZero_span _)).step
  obtain ⟨v,b⟩ := r.body body u
  exact ⟨v,.count (ctx.step.named name) e b⟩

private theorem capture_ (r : Reader p) : Emits Action (Capture p) := by
  rintro _ _ _ ⟨name,_,_,_,rhs,_,rfl,rfl⟩ _ ctx
  obtain ⟨u,val⟩ := r.term rhs ctx.step.step.step
  exact ⟨u.step,.capture (ctx.step.named name) val⟩

private theorem task (r : Reader p) : Emits Action (TaskScope p) := by
  rintro _ _ _ ⟨_,_,body,rfl⟩ _ ctx
  obtain ⟨u,valid⟩ := r.body body ctx.step.step
  exact ⟨u,.taskScope valid⟩

private theorem acquire (r : Reader p) : Emits Action (Acquiring p) := by
  rintro _ _ _ ⟨_,name,_,_,_,rhs,_,_,rfl,rfl⟩ _ ctx
  obtain ⟨u,val⟩ := r.term rhs ctx.step.step.step.step
  exact ⟨u.step,.usingOwner (ctx.step.step.named name) val⟩

private theorem command (r : Reader p) : Emits Action (Command p) := by
  intro _ _ _ h _ ctx
  unfold Command at h
  split at h
  · exact ret r h ctx
  · exact conditional r h ctx
  · exact while_ r h ctx
  · exact counted r h ctx
  all_goals try solve | obtain ⟨_,rfl,rfl⟩ := h; exact ⟨ctx.step.step,.transfer⟩
  · exact capture_ r h ctx
  · exact task r h ctx
  · exact acquire r h ctx
  · exact match_stmt r (branch_body r) h ctx
  · exact unpack r h ctx
  · exact named_update r h ctx

private theorem stated (r : Reader p) : Emits Action (Stated p) := by
  rintro _ _ _ ⟨_,form,rfl⟩ _ ctx
  obtain ⟨next,valid⟩ := command r form ctx
  exact ⟨next.next (remembered ..),valid⟩

theorem statement : Emits Action (StatementAt false) := by
  intro s x t h
  induction h with
  | node child _ form ih =>
    have line : Emits Action child := fun _ _ _ h => ih _ _ _ h
    have b : Emits Body (Braces child) := braces line
    intro _ ctx
    exact stated (p := partsAt false child) ⟨phrase b 1,b,line⟩ form ctx

theorem block_ : Emits Body (BlockAt false) := braces statement

theorem authored : Emits Body AuthoredBody := by
  intro _ _ _ h _ ctx
  cases h with
  | braced _ read => exact block_ read ctx
  | concise _ read =>
    obtain ⟨v,valid⟩ := returned ⟨phrase block_ 1,block_,statement⟩ read ctx.step
    exact ⟨v.next (remembered ..),Items.nil.push valid⟩

end ViveProofs.Inference.Origins.Tokens
