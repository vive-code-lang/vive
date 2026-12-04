-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Duties
import ViveProofs.Typing.Producer.Induction
import ViveProofs.Typing.Producer.Positions
import ViveProofs.Typing.Producer.CallReads

/-! Live positions and their parents at the frames visited by the compiler.
    The inductive step consumes the original inspection of the raw operation,
    before SSA renames any value operands. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Check.Flow.Product (Schema composite)

def positionPermit (g : Env) (op : Op) := decide (CalleeSignature g op ∧ NoScopedCopies g op)

private theorem follows_position {P : Frame → Prop} (old : P pt.frame)
    (after_ : ∀ outcome, P (advance g pt op outcome).frame) :
    Follows g (fun _ => P) pc pt (.step op y n) := by
  intro k t edge
  cases edge <;> first | exact old | exact after_ _

theorem FormedBody.activeSites (ok : FormedBody p q plan) (sent : Issued q c table) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts)
    (sig : Signature (env p q.decl plan)) (nom : Nominals (env p q.decl plan))
    (permissions : EveryVisited q.code (positionPermit (env p q.decl plan))) (hit : table pc = some row) :
    ActiveOrigins (env p q.decl plan) row.live := by
  let g := env p q.decl plan
  have rule : Maintained g c q.code facts (fun _ => ActiveOrigins g) := by
    refine ⟨ActiveOrigins.entry g,fun {pc} => sent.stableMerge (ActiveOrigins g) (fun old fit => old.weaken fit) (pc:=pc),?_⟩
    intro pc pt ins legal fact old fetch inspected
    cases ins with
    | step op y n =>
      obtain ⟨raw,r,source,rfl,_,_,ran⟩ := inspected
      have types := sent.checked_operand (links.operands plan) source fetch ran
      have active := Vacancies.PrincipalFacts.visited best (Array.getElem?_eq_some_iff.mp fetch).1 fact
      have allowed : CalleeSignature g (r.operation raw) ∧ NoScopedCopies g (r.operation raw) :=
        of_decide_eq_true (permissions _ _ _ _ active fetch)
      apply follows_position old
      intro outcome
      exact old.retire.advanceAt sig nom allowed.1 types.1
    | _ => intro k t edge; cases edge <;> exact old
  exact ok.maintains sent links best rule hit

theorem FormedBody.positioned (ok : FormedBody p q plan) (sent : Issued q c table) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts)
    (scope_ : PositionScope (env p q.decl plan)) (homes : DescriptorHomes (env p q.decl plan))
    (permissions : EveryVisited q.code (positionPermit (env p q.decl plan))) (hit : table pc = some row) :
    Positioned (env p q.decl plan) row.live := by
  let g := env p q.decl plan
  have rule : Maintained g c q.code facts (fun _ => Positioned g) := by
    refine ⟨scope_.signature.positioned scope_.layout,fun {pc} => sent.stableMerge (Positioned g)
      (fun old fit => old.weaken scope_.signature scope_.layout scope_.protects fit) (pc:=pc),?_⟩
    intro pc pt ins legal fact old fetch inspected
    cases ins with
    | step op y n =>
      obtain ⟨raw,r,source,rfl,ready,_,ran⟩ := inspected
      have types := sent.checked_operand (links.operands plan) source fetch ran
      have active := Vacancies.PrincipalFacts.visited best (Array.getElem?_eq_some_iff.mp fetch).1 fact
      have allowed : CalleeSignature g (r.operation raw) ∧ NoScopedCopies g (r.operation raw) :=
        of_decide_eq_true (permissions _ _ _ _ active fetch)
      obtain ⟨header_,copy⟩ := allowed
      have schema : Schema g := ⟨scope_.signature,scope_.nominals,links.anchors⟩
      have open_ := schema.openFields links.roles types
      have matched := sent.aggregates (plan:=plan) links.origins links.records
      have formed := ready.formed legal
      have use_ : PositionUse g (retire g pt.frame (r.operation raw)) (r.operation raw) :=
        matched.positionUse schema (sent.reuse formed) scope_.protects old.retire types ran (by
          intro n ts args ws eq
          subst raw
          rw [Allocation.map_call] at types ⊢
          exact links.call_duties sent links.origins formed types ran)
      apply follows_position old
      intro outcome
      exact old.retire.advance scope_ header_ homes types use_ open_ copy
    | _ => intro k t edge; cases edge <;> exact old
  exact ok.maintains sent links best rule hit

end ViveProofs.Typing.Producer
