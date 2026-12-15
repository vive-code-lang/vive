-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Arguments
import ViveProofs.Typing.Producer.Scopes

/-! The source walk's checks on actual arguments apply to the
    same formals used by the published graph. This includes mutable
    loans, both supplied values and fresh destinations, and the
    register operands of every window preflight. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.AccessFacts (Guarded)

theorem Links.call_duties (links : Links p q c) (made : Issued q c t) (names : Names q.decl)
    (legal : Check.MergeableFrame (env p q.decl plan).slots f)
    (types : HasOperands (env p q.decl plan) (.call n ts args ws))
    (ok : Check.transfer c.scope pc (SlotState.hasLoan f) f (.call n ts args preflight_) = .ok out) :
    Obligations (env p q.decl plan) f (.call n ts args ws) := by
  let g := env p q.decl plan
  have arity := (applicable_shape types.1).2
  have expected (d) (found : Check.findProc c.scope.program n = .ok d) := links.formal arity found
  have kinds i : ScalarInputs.scalarType c.scope.decl (c.scope.slot i).ty = ScalarInputs.scalarType g.caller (g.ty i) := by
    rw [←made.ty (p:=p) (plan:=plan)]
    cases g.ty i <;> try rfl
    rename_i name
    have h := congrArg (fun d => ScalarInputs.scalarType d (.var name)) made.visible
    simp only [ValueInputs.bodyScope,Id.run,pure] at h
    split at h <;> exact h.symm
  have same d (found : Check.findProc c.scope.program n = .ok d) : Check.Flow.Arguments.Alignment c.scope g d args :=
    ⟨kinds,.inr ⟨made.parents names links.records,(expected d found).2.2⟩,
      .inr ⟨made.childWindows,links.names d (found_mem found)⟩⟩
  have bound : ∀ i ∈ args, i < f.size := fun _ h => legal.1 ▸ Check.Flow.Arguments.bound types h
  obtain ⟨d,found,formals⟩ := Check.Flow.Arguments.formal_aligned same links.records
    (fun _ got => (expected _ got).2.1) bound ok
  obtain ⟨target,linked,same⟩ := (expected d found).1
  exact ⟨target,linked,(Admission.actuals_eq same).mpr formals⟩

theorem Links.call_reads (links : Links p q c) (made : Issued q c t) (names : Names q.decl)
    (legal : Check.MergeableFrame (env p q.decl plan).slots f)
    (types : HasOperands (env p q.decl plan) (.call n ts args ws)) (guards : Guarded (env p q.decl plan) (.call n ts args ws))
    (sep : Separates (env p q.decl plan) f (.call n ts args ws))
    (ok : Check.transfer c.scope pc (SlotState.hasLoan f) f (.call n ts args ws) = .ok out) :
    Reads (env p q.decl plan) f (.call n ts args ws) := by
  have rule := links.call_duties made names legal types ok
  exact Check.Flow.AccessFacts.checked_reads ok (Check.Flow.AccessFacts.call ok) rule rfl .call
    (made.reuse legal) legal.1 made.ty types guards sep

end ViveProofs.Typing.Producer
