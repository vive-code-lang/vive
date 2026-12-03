-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Invocation
import ViveProofs.Typing.Producer.Links

/-! Compare the call transfer against the actual named declaration
    selected in the final graph. Scoped products and fresh borrowed
    results retain their declared caller origins on each exit. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem Issued.parents (made : Issued q c t) (names : Names q.decl) :
    Check.Flow.Parents c.scope (env p q.decl plan) := by
  constructor
  · obtain ⟨_,d,_,_,_,rfl⟩ := made.recorded.trace.configured
    exact Check.indexedSlot d
  · exact fun i => (made.ty i).symm
  · exact fun i o => made.unnamed o
  exact fun i ns v o h => made.declared names o h

private theorem described (records : Check.SameLookup rs ts) (h : Described ts d) : Described rs d := by
  intro s mem
  obtain ⟨borrow,names,product⟩ := h s mem
  exact ⟨borrow,names,fun nil => product ((records.roots s.ty).symm.trans nil)⟩

theorem Links.formal {args : List Nat} (h : Links p q c) (typed : Resolved p root plan)
    (at_ : (env p q.decl plan).callee n = some d) (arity : args.length = d.args.length)
    (found : Check.findProc c.scope.program n = .ok candidate) :
    Admission.callBoundary d = Admission.callBoundary candidate ∧
      Described c.scope.program.records candidate ∧ args.length = candidate.args.length := by
  obtain ⟨target,lookup,same⟩ := h.calls.find found
  have mem : target ∈ p.procs := (findDecl?_member lookup).1
  simp only [env,lookup,Option.map] at at_
  cases Option.some.inj at_
  have law := (signature_of_resolved typed mem).described
  refine ⟨same,?_,arity.trans (Admission.arity_eq same)⟩
  apply Admission.boundary_described.mp
  rw [←same]
  exact Admission.boundary_described.mpr (described h.records law)

private theorem arriving :
    Check.Flow.promote c (.step (.call name ts args ws) y n) row = row := by
  simp [Check.Flow.promote,Check.Flow.retireWindows,pure,bind,Id.run]

theorem Links.invokes (h : Links p q c) (made : Issued q c tab) (names : Names q.decl) (typed : Resolved p root plan)
    (r : ReadMap) (op_ : op = Op.call name ts args ws) (shape : Shape (env p q.decl plan) (r.operation op))
    (pt : Point) (row : Check.Flow.Payload)
    (hit : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  subst op
  rw [Allocation.map_call] at shape ⊢
  rw [arriving] at hit
  obtain ⟨d,callee,app⟩ := shape
  have rule (candidate) (found : Check.findProc c.scope.program name = .ok candidate) :=
    h.formal typed callee app.2.1 found
  have law := (made.parents (p:=p) (plan:=plan) names).produces (pc:=pc) (held:=held) (s:=row.live)
    (ts:=ts) (windows:=ws) (fun candidate found => (rule candidate found).2)
  unfold Result.Ensures at law
  obtain ⟨target,found,eq⟩ := law _ hit
  have contract := (rule target found).1
  simp only [advance,result_call callee,Admission.callFrame_eq contract]
  exact Prod.mk.inj eq

end ViveProofs.Typing.Producer
