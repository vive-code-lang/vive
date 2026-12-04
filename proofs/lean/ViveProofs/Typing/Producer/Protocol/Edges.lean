-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Geometry

/-! Authority transitions and both joined-worker continuations follow feasible edges of the checked graph. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open ProcFlow (Visited)

private theorem single (op : Vive.Std.Operation) (h : (show Op from .protocol op).canTakeFailure = false)
    (g : Vive.Standard.Ctx) :
    (Vive.Standard.rules.prim (Typing.authority op) g).all (·.2.isNone) := by
  obtain ⟨⟨slots,⟨tx,rx⟩⟩,pub,txn⟩ := g
  cases op <;> try contradiction
  case channel op =>
    cases op <;> try contradiction
    rename_i side
    cases tx <;> cases rx <;> cases side <;> rfl
  case publication op =>
    cases op <;> try contradiction
    cases pub <;> try rfl
    rename_i a; cases a <;> rfl
  case transaction op =>
    cases op <;> try contradiction
    case invoke action =>
      cases action <;> try contradiction
      cases txn <;> try rfl
      rename_i a; cases a <;> try rfl
      rename_i phase; cases phase <;> rfl
    case finish ret =>
      cases txn <;> try rfl
      rename_i a; cases a <;> try rfl
      rename_i phase; cases ret <;> cases phase <;> rfl

theorem failure (hit : Vive.Standard.rules.prim (Typing.authority op) g = some next_)
    (arm : v ∈ next_.2.toList) : (show Op from .protocol op).canTakeFailure := by
  cases e : (show Op from .protocol op).canTakeFailure
  · have empty := single op e g
    rw [hit,Option.all_some,Option.mem_toList.mp arm] at empty
    contradiction
  rfl

theorem yes (here : Visited code pc) (hit : code[pc]? = some (.step op y n)) : Visited code y :=
  here.edge hit List.mem_cons_self

theorem no (here : Visited code pc) (hit : code[pc]? = some (.step op y n)) (enabled : op.canTakeFailure) : Visited code n :=
  here.edge hit (by simp [Instr.successors,Instr.edges,enabled])

theorem arms (here : Visited q.code pc) (hit : Parallel.site q pc = .ok site) :
    Visited q.code site.leftPC ∧ Visited q.code site.rightYes ∧ Visited q.code site.rightNo ∧
    (∀ a b, Visited q.code (site.continuation a b)) ∧ Visited q.code site.unstarted := by
  obtain ⟨_,gate,⟨_,l⟩,⟨_,ry,rn⟩⟩ := Reference.ParallelReturn.site_calls q pc site hit
  have left := yes here gate
  have good := yes left l
  have bad := no left l rfl
  refine ⟨left,good,bad,?_,no here gate rfl⟩
  intro a b
  cases a <;> cases b
  · exact no bad rn rfl
  · exact yes bad rn
  · exact no good ry rfl
  exact yes good ry

def LiveCalls (p : Checked) (q : CheckedProc) :=
  ∀ {pc : Nat} {n ts args ws y z}, Visited q.code pc → q.code[pc]? = some (.step (.call n ts args ws) y z) →
    (p.findProc? n).isSome

theorem LiveCalls.workers (ok : LiveCalls p q) (here : Visited q.code pc) (hit : Parallel.site q pc = .ok s) :
    (p.findProc? s.left.name).isSome ∧ (p.findProc? s.right.name).isSome := by
  obtain ⟨l,ry,_,_⟩ := arms here hit
  obtain ⟨_,_,⟨_,a⟩,⟨_,b,_⟩⟩ := Reference.ParallelReturn.site_calls q pc s hit
  exact ⟨ok l a,ok ry b⟩

theorem LiveCalls.connected (ok : LiveCalls p q) (here : Visited q.code pc) (hit : q.code[pc]? = some ins) :
    Capabilities.linked p q pc ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case call => exact ok here hit
  case joinStart =>
    unfold Capabilities.linked
    cases e : Parallel.site q pc
    · simp only [e]; rfl
    obtain ⟨a,b⟩ := ok.workers here e
    simp only [e,Except.toOption,Option.all_some,a,b,Bool.true_and]

end ViveProofs.Typing.Producer.Protocol
