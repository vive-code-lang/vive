-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Invocation
import ViveProofs.Typing.Producer.Links

/-! Compare the call transfer against the actual named declaration
    selected in the final graph. Scoped products and fresh borrowed
    results retain their declared caller origins on each exit. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem Issued.windowHomes (made : Issued q c t) (records : Check.SameLookup c.scope.program.records p.records) :
    WindowHomes.ofSlots c.scope.slot c.scope.program.records = (env p q.decl plan).windowHomes := by
  simp only [Env.windowHomes, WindowHomes.ofSlots, WindowHomes.mk.injEq]
  refine ⟨funext (fun i => (made.ty i).symm),?_,funext records.windowOwner⟩
  funext i
  simpa using congrArg Slot.placeHome (made.home (p:=p) (plan:=plan) i).symm

theorem Issued.parents (made : Issued q c t) (names : Names q.decl)
    (records : Check.SameLookup c.scope.program.records p.records) :
    Check.Flow.Parents c.scope (env p q.decl plan) := by
  constructor
  · obtain ⟨_,d,_,_,_,rfl⟩ := made.recorded.trace.configured
    exact Check.indexedSlot d
  · exact fun i => (made.ty i).symm
  · exact made.windowHomes records
  · exact fun i o => made.unnamed o
  exact fun i ns v o h => made.declared names o h

def arityMatches (g : Env) : Op → Prop
  | .call n _ args _ => Found (g.callee n) fun d => args.length = d.args.length
  | _ => True

instance : Decidable (arityMatches g op) := by unfold arityMatches; split <;> infer_instance
instance : Decidable (Plain.Apart op) := by unfold Plain.Apart; split <;> infer_instance

def Applicable (g : Env) (op : Op) := Plain.Apart op ∧ arityMatches g op

instance : Decidable (Applicable g op) := by unfold Applicable; infer_instance

theorem applicable_shape (h : Shape g op) : Applicable g op := by
  refine ⟨Plain.apart_of_shape h,?_⟩
  unfold arityMatches
  split <;> try trivial
  obtain ⟨d,at_,app⟩ := h
  exact ⟨d,at_,app.2.1⟩

theorem Links.applicable {pc : Nat} (links : Links p q c) (sent : Issued q c t)
    (fetch : q.code[pc]? = some (.step op y n)) : Applicable (env p q.decl plan) op := by
  rcases (sent.resolved (links.operands plan) fetch).resolved with types | pending
  · exact applicable_shape types.1
  unfold Check.OperandScope.Deferred at pending
  split at pending <;> first | contradiction | exact ⟨trivial,trivial⟩

theorem found_mem {d : Proc} (lookup : Check.findProc raw name = .ok d) : d ∈ raw.procs := by
  unfold Check.findProc at lookup
  cases hit : findDecl? raw.procs Proc.name name <;> rw [hit] at lookup <;> try contradiction
  cases Except.ok.inj lookup
  exact (findDecl?_member hit).1

theorem Links.formal {args : List Nat} (h : Links p q c)
    (arity : Found ((env p q.decl plan).callee n) fun d => args.length = d.args.length)
    (found : Check.findProc c.scope.program n = .ok candidate) :
    (∃ d, (env p q.decl plan).callee n = some d ∧ Admission.callBoundary d = Admission.callBoundary candidate) ∧
    Described c.scope.program.records candidate ∧ args.length = candidate.args.length := by
  obtain ⟨target,lookup,same⟩ := h.calls.find found
  have at_ : (env p q.decl plan).callee n = some target.decl := by simp only [env,lookup,Option.map]
  refine ⟨⟨target.decl,at_,same⟩,h.inputs candidate (found_mem found),?_⟩
  obtain ⟨d,read,len⟩ := arity
  cases Option.some.inj (read.symm.trans at_)
  exact len.trans (Admission.arity_eq same)

private theorem arriving :
    Check.Flow.promote c (.step (.call name ts args ws) y n) row = row := by
  simp [Check.Flow.promote,Check.Flow.retireWindows,pure,bind,Id.run]

theorem Links.invokes (h : Links p q c) (made : Issued q c tab) (names : Names q.decl)
    (r : ReadMap) (op_ : op = Op.call name ts args ws) (arity : arityMatches (env p q.decl plan) (r.operation op))
    (pt : Point) (row : Check.Flow.Payload)
    (hit : Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (r.operation op) false).frame := by
  subst op
  rw [Allocation.map_call] at arity ⊢
  rw [arriving] at hit
  have rule (candidate) (found : Check.findProc c.scope.program name = .ok candidate) :=
    h.formal arity found
  have law := (made.parents (p:=p) (plan:=plan) names h.records).produces (pc:=pc) (held:=held) (s:=row.live)
    (ts:=ts) (windows:=ws) (fun candidate found => (rule candidate found).2)
  unfold Result.Ensures at law
  obtain ⟨target,found,eq⟩ := law _ hit
  obtain ⟨d,callee,contract⟩ := (rule target found).1
  simp only [advance,result_call callee,Admission.callFrame_eq contract]
  exact Prod.mk.inj eq

end ViveProofs.Typing.Producer
