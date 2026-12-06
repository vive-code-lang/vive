-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Children
import ViveProofs.Typing.Producer.Creation

/-! The source worklist and the selected write agree on a slice’s
    child loan, including bounds copied into private value inputs. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem Issued.child {pc : Nat} (sent : Issued q c t) (names : Names q.decl)
    (records : Check.SameLookup c.scope.program.records p.records) (r : ReadMap)
    (orig : c.code[pc]? = some (.step op y n)) (fetch : q.code[pc]? = some (.step (r.operation op) y n))
    (bounds : ¬Unbounded q.decl (r.operation op)) (pt : Point) (row : Check.Flow.Payload)
    (ran : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  have keep := sent.children (fun h => bounds (.inl h))
  have bears : coordinates op := by
    cases eq : coordinates op
    · exact (bounds (.inr ((coordinates_eq _ _).trans eq))).elim
    rfl
  unfold coordinates at bears
  split at bears <;> try contradiction
  rename_i dst first count
  obtain ⟨eq,_,_⟩ := IR.Instruction.step.inj (Option.some.inj (fetch.symm.trans (keep _ (some dst) _ _ _ _ orig)))
  rw [eq]
  simp [Check.Flow.promote,Check.Flow.retireWindows,Id.run,pure] at ran
  exact (sent.parents (p:=p) (plan:=plan) names records).slice sent.childWindows (sent.origins _).symm ran

end ViveProofs.Typing.Producer
