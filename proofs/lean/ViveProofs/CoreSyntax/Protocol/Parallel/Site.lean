-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Parallel.Selectors
import Vive.Core.Requirements.Captures
import Vive.Core.Check.Capabilities

/-! Every join gate visited by production requirement inference
    binds both workers and checks all written claims, including
    the right-hand calls after either possible left outcome. -/
namespace ViveProofs.CoreSyntax.Protocol.Parallel
open Vive.Core (Proc Checked CheckedProc)
open Vive.Core.IR (Grants GrantCut)
open Vive.Core.Parallel (Site)
open Vive.Core.Parallel.Grant
open Vive.Std (Library)
open Vive.Std.GrantSyntax (sideName)
open Vive.Std.Primitives (grantCut?)
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)
open Vive.Core.Parallel (site gateUses workerUses)
open Vive.Core.Requirements (Inference)

def Meets (q : CheckedProc) (s : Site) (l r : CheckedProc) (rightPC : Nat) :=
  Both q.decl.imports l.decl.capabilities.entry r.decl.capabilities.entry (allocation q s l.decl r.decl)
    (requested q s.leftPC) (requested q rightPC)

def Routes (q : CheckedProc) (s : Site) (l r : CheckedProc) :=
  Meets q s l r s.rightYes ∧ Meets q s l r s.rightNo

theorem model : (allocation q s l r).model = Vive.Core.Capabilities.forkCut q s l r := rfl

theorem inferred (h : q.decl.body[s.gate]!.grantCut = none) :
    allocation q s l r = l.capabilities.entry.forkCut r.capabilities.entry := by
  simp [allocation,h]

private theorem ok_bind (a : α) (f : α → Result β) : ((.ok a : Result α) >>= f) = f a := rfl

private theorem followed (a b : Result Unit) : (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a <;> simp [bind,Except.bind]

theorem check_iff {p : Checked} {s : Site}
    (l : p.findProc? s.left.name = some x) (r : p.findProc? s.right.name = some y) :
    Vive.Core.Parallel.Grant.check p q s = .ok () ↔ Routes q s x y := by
  have left : p.procedure s.left.name = .ok x := by rw [Checked.procedure,l]; rfl
  have right : p.procedure s.right.name = .ok y := by rw [Checked.procedure,r]; rfl
  unfold Vive.Core.Parallel.Grant.check Routes Meets
  dsimp only
  split
  · rename_i empty_
    obtain ⟨⟨a,b⟩,c⟩ : (requested q s.leftPC = [] ∧ requested q s.rightYes = []) ∧ requested q s.rightNo = [] := by
      simpa [Bool.and_eq_true] using empty_
    rw [a,b,c]
    exact ⟨fun _ => ⟨.empty,.empty⟩,fun _ => rfl⟩
  · simp only [left,right,ok_bind]
    by_cases same : requested q s.rightNo = requested q s.rightYes
    · simp [same,followed,pair_iff,pure,Except.pure]
    · simp [same,followed,pair_iff]

private theorem callee (h : workerUses p loc arity slots acc arm = .ok out) :
    ∃ v, p.findProc? arm.name = some v := by
  cases e : p.findProc? arm.name
  · simp only [workerUses,e] at h; contradiction
  · exact ⟨_,rfl⟩

def Resolved (p : Checked) (q : CheckedProc) (pc : Nat) :=
  ∃ s l r, site q pc = .ok s ∧ p.findProc? s.left.name = some l ∧ p.findProc? s.right.name = some r ∧ Routes q s l r

theorem resolved (h : gateUses p q arity slots acc pc = .ok out) : Resolved p q pc := by
  unfold gateUses at h
  obtain ⟨s,read,h⟩ := bind_ok h
  obtain ⟨_,grant,h⟩ := bind_ok h
  obtain ⟨_,a,b⟩ := bind_ok h
  obtain ⟨l,found⟩ := callee a
  obtain ⟨r,right⟩ := callee b
  refine ⟨s,l,r,?_,found,right,(check_iff found right).mp ?_⟩
  · cases e : site q pc <;> simp_all [Except.mapError]
  · cases e : Vive.Core.Parallel.Grant.check p q s <;> simp_all [Except.mapError]

theorem checked (h : Inference p instances seeds table) (proc : q ∈ p.procs) (gate : q.code[pc]? = some (.step .joinStart yes no)) :
    Resolved p q pc := by
  obtain ⟨_,_,used⟩ := h.gate_uses proc gate
  exact resolved used

end ViveProofs.CoreSyntax.Protocol.Parallel
