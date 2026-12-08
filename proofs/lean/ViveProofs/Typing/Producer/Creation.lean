-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Creation.Writes
import ViveProofs.Typing.Producer.Local
import ViveProofs.Typing.Producer.Invocations
import ViveProofs.Typing.Producer.Stationary

/-! Compare the initial slot states of primitive writes to the
    declared instruction. Only written slots participate. An
    unrelated named position in the frame has its own lifetime. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Check.Flow

theorem direct_map (r : ReadMap) (op : Op) : Creation.direct (r.operation op) = Creation.direct op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

theorem backed_map (r : ReadMap) (op : Op) : Creation.Backed g (r.operation op) = Creation.Backed g op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

private theorem creates_map (r : ReadMap) (op : Op) : Creation.creates g (r.operation op) = Creation.creates g op := by
  funext i
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o =>
    cases o <;> first | rfl | rw [Allocation.table_eq]
  case caseOf _ _ _ b => cases b <;> rfl

private theorem run_map (r : ReadMap) (op : Op) : Creation.run g f (r.operation op) = Creation.run g f op := by
  unfold Creation.run
  rw [Plain.restores_eq,creates_map,changes_remap]

private theorem child (bound : Unbounded d op) : Creation.noChild d op := by
  unfold Creation.noChild
  split <;> try trivial
  exact Unbounded.window bound

theorem Links.create {pc : Nat} (links : Links p q c) (sent : Issued q c t) (r : ReadMap)
    (types : HasOperands (env p q.decl plan) (r.operation op)) (target : q.code[pc]? = some (.step (r.operation op) y n))
    (local_ : Creation.direct (r.operation op)) (bound : Unbounded q.decl (r.operation op))
    (pt : Point) (row : Check.Flow.Payload)
    (observed : Check.Flow.Retirement.Observed c pc op y n row)
    (ran : Check.transfer c.scope pc blocked (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  let g := env p q.decl plan
  have bounded : Unbounded c.scope.decl op := by simpa [Unbounded,sent.childWindows,coordinates_eq] using bound
  have copies := (sent.resolved (links.operands plan) target).copies
  have writes := Creation.writes (links.scope plan) local_ types copies (child bound)
  have apart := Plain.apart_of_shape types.1
  have raw := (direct_map r op).symm.trans local_
  rw [Plain.apart_eq] at apart
  have use_ := Creation.computes (g:=g) (sent.parents links.origins links.records) raw apart (child bounded)
    (s:=retire g row.live (r.operation op)) (pc:=pc) (blocked:=blocked)
  rw [sent.retired (p:=p) (plan:=plan) (r:=r) observed] at ran
  unfold Result.Ensures at use_
  obtain ⟨yes,no⟩ := Prod.mk.inj (use_ _ ran)
  simp only [advance]
  rw [Creation.result local_ writes,Plain.failure (Creation.direct_local local_),run_map]
  exact ⟨yes,no⟩

end ViveProofs.Typing.Producer
