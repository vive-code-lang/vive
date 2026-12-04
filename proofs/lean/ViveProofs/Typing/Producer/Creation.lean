-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Sources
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
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl
  case caseOf _ _ _ b => cases b <;> rfl

private theorem run_map (r : ReadMap) (op : Op) : Creation.run g f (r.operation op) = Creation.run g f op := by
  unfold Creation.run
  rw [Plain.restores_eq,creates_map,changes_remap]

def Created (d : Proc) (op : Op) :=
  Creation.direct op ∧ (Unbounded d op → Creation.Writes (env default d {}) op) ∧ Creation.Backed (env default d {}) op

instance : Decidable (Created d op) := by unfold Created; infer_instance

theorem Created.writes (h : Created d op) (bound : Unbounded d op) : Creation.Writes (env p d plan) op := h.2.1 bound

theorem Created.backed (h : Created d op) : Creation.Backed (env p d plan) op := h.2.2

private theorem child (bound : Unbounded d op) : Creation.noChild d op := by
  unfold Creation.noChild
  split <;> try trivial
  exact Unbounded.window bound

theorem Issued.create (sent : Issued q c t) (names : Names q.decl) (r : ReadMap)
    (creates_ : Created q.decl (r.operation op))
    (bound : Unbounded q.decl (r.operation op))
    (apart : Plain.Apart (r.operation op)) (pt : Point) (row : Check.Flow.Payload)
    (promoted : Check.Flow.Retirement.Ready (env p q.decl plan) row.live (r.operation op))
    (ran : Check.transfer c.scope pc blocked (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  let g := env p q.decl plan
  have bounded : Unbounded c.scope.decl op := by simpa [Unbounded,sent.childWindows,coordinates_eq] using bound
  have local_ := creates_.1
  have raw := (direct_map r op).symm.trans local_
  rw [Plain.apart_eq] at apart
  have use_ := Creation.computes (g:=g) (sent.parents names) raw apart (child bounded)
    (s:=retire g row.live (r.operation op)) (pc:=pc) (blocked:=blocked)
  rw [sent.retired promoted] at ran
  unfold Result.Ensures at use_
  obtain ⟨yes,no⟩ := Prod.mk.inj (use_ _ ran)
  simp only [advance]
  rw [Creation.result local_ (creates_.writes bound),Plain.failure (Creation.direct_local local_),run_map]
  exact ⟨yes,no⟩

end ViveProofs.Typing.Producer
