-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Expression
import ViveProofs.Scheduling.Scope.Pending
import Vive.Surface.Elaboration.Statements

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

open Vive.Surface.Elaboration ViveProofs.Parser

private theorem samePending {s t : Problem} (h : context s = context t) : s.pending = t.pending :=
  congrArg Context.pending h

private theorem freshPending (ok : Reads (fresh ty) s v t) : s.pending = t.pending := by
  cases ok
  rfl

/-- The optional right operand of a short circuit has precisely the
    pending names left by its left operand. The short and long paths
    carry equivalent obligations into the enclosing expression. -/
theorem short_circuit (ok : Reads (Elaboration.expression (.binary op a b) ctx) s x t)
    (lazy_ : op.text = "&&" ∨ op.text = "||") :
    ∃ ty before l mid r after, before.pending = s.pending ∧
      Reads (Elaboration.expression a (some ty)) before l mid ∧
      Reads (Elaboration.expression b (some ty)) mid r after ∧
      Same mid.pending after.pending ∧ t.pending = after.pending := by
  obtain ⟨_,_,input,core,output⟩ := (expected _ ctx).run ok
  simp only [expressionCore.eq_def] at core
  rw [binaryExpr.eq_def] at core
  have cond : (op.text == "&&" || op.text == "||") = true := by simpa using lazy_
  simp [cond,and_assoc,samePending_iff] at core
  obtain ⟨ty,before,created,mid,⟨l,left⟩,after,⟨r,right⟩,same,stamp⟩ := core
  exact ⟨ty,before,l,mid,r,after,((samePending input).trans (freshPending created)).symm,left,right,same,
    (samePending output).symm.trans (noted stamp).2.1⟩

private structure Complete (p : Solve Bool) : Prop where
  output : Reads p s b t → b = true ∧ t.pending.isEmpty

private theorem Complete.settled : Complete (Elaboration.settled site >>= fun _ => pure true) := by
  constructor
  intro q b u ok
  obtain ⟨_,_,before,after⟩ := (reads_bind ..).mp ok
  obtain ⟨rfl,rfl⟩ := (reads_pure ..).mp after
  obtain ⟨empty,rfl⟩ := settled_iff.mp before
  exact ⟨rfl,empty⟩

private theorem Complete.then_ {p : Solve α} {f : α → Solve Bool} (next : ∀ x, Complete (f x)) :
    Complete (p >>= f) := by
  constructor
  intro _ _ _ ok
  obtain ⟨_,_,_,rest⟩ := (reads_bind ..).mp ok
  exact (next _).output rest

/-- A return transfers control only after consuming every outstanding
    observation in the current task scope. -/
theorem return_settled (ok : Reads (Elaboration.statement (.ret site value) cap visit) s done_ t) :
    done_ = true ∧ t.pending.isEmpty := by
  have law : Complete (Elaboration.statement (.ret site value) cap visit) := by
    unfold Elaboration.statement
    cases value <;> repeat' first
      | intro _
      | with_reducible exact Complete.settled
      | with_reducible apply Complete.then_
      | simp only [pure_bind]
      | split
  exact law.output ok

/-- A break or continue crossing the scope boundary must settle all
    local observations. A transfer inside an inner loop preserves
    the obligations it inherited from its enclosing scope. -/
theorem transfer_iff : Reads (Elaboration.statement (.transfer token) cap visit) s flag t ↔
    0 < s.inside ∧ (s.inside = s.taskDepth → s.pending.isEmpty) ∧ s = t ∧ flag = true := by
  simp [Elaboration.statement,reads_ite,and_assoc]
  by_cases h : s.inside = s.taskDepth <;> simp [h,Nat.pos_iff_ne_zero,and_comm]

private theorem parentResultSame {s t : Problem} (h : context s = context t) : s.result = t.result :=
  congrArg Context.result h

private theorem resolved (ok : Reads (known site v msg) s ty t) :
    (s.store.typeOf v).1 = some ty ∧ s.pending = t.pending := by
  unfold known at ok
  obtain ⟨value,_,assigned,rest⟩ := (reads_bind ..).mp ok
  cases value
  · exact (atSite_failed rest).elim
  · cases rest
    change EStateM.Result.ok _ _ = .ok _ _ at assigned
    obtain ⟨eq,rfl⟩ := EStateM.Result.ok.inj assigned
    exact ⟨eq,rfl⟩

/-- At the propagation boundary, the operand's error has the same
    type as the enclosing return's error. Both paths leave the scope
    with all of its observations consumed. -/
theorem propagates (ok : Reads (Elaboration.expression (.propagate token operand) ctx) s x t) :
    ∃ outer payload err p v u,
      s.result = .result outer err ∧ p.pending = s.pending ∧ Reads (Elaboration.expression operand) p v u ∧
      u.pending.isEmpty ∧ (u.store.typeOf v).1 = some (.result payload err) ∧ t.pending.isEmpty := by
  obtain ⟨p,q,input,core,output⟩ := (expected _ ctx).run ok
  simp only [expressionCore.eq_def] at core
  simp [reads_ite,and_assoc] at core
  split at core
  · rename_i outer err parent
    simp [reads_ite,and_assoc] at core
    obtain ⟨_,v,u,operandOk,closed,type_,b,known,emit⟩ := core
    split at emit
    · rename_i payload failure
      simp [reads_ite] at emit
      obtain ⟨match_,_,_,fresh,stamp⟩ := emit
      rw [match_] at known
      obtain ⟨ty,same⟩ := resolved known
      refine ⟨outer,payload,err,p,v,u,(parentResultSame input).trans parent,(samePending input).symm,
        operandOk,closed,ty,?_⟩
      rw [← samePending output,(noted stamp).2.1,← freshPending fresh,←same]
      exact closed
    · exact (atSite_failed emit).elim
  · exact (atSite_failed core).elim

end ViveProofs.Scheduling.Scope
