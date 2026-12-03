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

def PositionOperands (g : Env) (code : Array Instr) :=
  ∀ {pc : Nat} {op y n}, code[pc]? = some (.step op y n) → HasOperands g op ∧ CalleeSignature g op ∧ NoScopedCopies g op

private theorem follows_position (old : Positioned g pt.frame)
    (after_ : ∀ outcome, Positioned g (advance g pt op outcome).frame) :
    Follows g (fun _ => Positioned g) pc pt (.step op y n) := by
  intro k t edge
  cases edge <;> first | exact old | exact after_ _

theorem FormedBody.positioned (ok : FormedBody p q plan) (sent : Issued q c table) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts)
    (scope_ : PositionScope (env p q.decl plan)) (homes : DescriptorHomes (env p q.decl plan))
    (typed : PositionOperands (env p q.decl plan) q.code) (hit : table pc = some row) :
    Positioned (env p q.decl plan) row.live := by
  let g := env p q.decl plan
  have rule : Maintained g c q.code facts (fun _ => Positioned g) := by
    refine ⟨scope_.signature.positioned scope_.layout,fun {pc} => sent.stableMerge (Positioned g)
      (fun old fit => old.weaken scope_.signature scope_.layout scope_.protects fit) (pc:=pc),?_⟩
    intro pc pt ins legal _ old fetch inspected
    cases ins with
    | step op y n =>
      obtain ⟨raw,r,_,rfl,_,ran⟩ := inspected
      obtain ⟨types,header_,copy⟩ := typed fetch
      have schema : Schema g := ⟨scope_.signature,scope_.nominals,links.anchors⟩
      have open_ := schema.openFields links.roles types
      have matched := sent.aggregates (plan:=plan) ok.1.1 links.records
      have use_ : PositionUse g pt.frame (r.operation raw) :=
        matched.positionUse schema (sent.reuse legal) scope_.protects old types ran (by
          intro n ts args ws eq
          subst raw
          rw [Allocation.map_call] at types ⊢
          exact links.call_duties sent ok.1.1 legal types ran)
      have same : retire g pt.frame (r.operation raw) = pt.frame := (ok.1.stationary fetch).retired
      apply follows_position old
      intro outcome
      simp only [advance,same]
      exact old.advance scope_ header_ homes types use_ open_ copy
    | _ => intro k t edge; cases edge <;> exact old
  exact ok.maintains sent links best rule hit

end ViveProofs.Typing.Producer
