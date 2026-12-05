-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Authorizations
import Vive.Core.Typing.Anchors
import Vive.Core.Disposal.Specialization

/-! Structural permissions of a feasible primitive in a selected instance
    follow from checked source operands and the actual type arguments. -/
namespace ViveProofs.Packages.Resolution

open Vive.Core Vive.Core.Typing
open Requirements (Valid)
open Check.OperandScope (delayed)
open ViveProofs.Typing.Producer (produced_permissions)

private theorem slot (sig : Signature g) (i : Nat) : SlotType g.records g.caller.params (g.ty i) := by
  by_cases hi : i < g.slots.size
  · exact (sig.declared hi).1
  simp only [Env.ty,Env.slot,getElem?_neg g.slots i hi,Option.getD_none]
  exact Formed.integer

private theorem referent (src : SlotType rs ps t) : Representation rs ps t.referent := by
  cases t <;> first | exact src.representation | exact .inr ⟨_,src⟩

private theorem buf (sig : Signature g) (read : g.ty i = .buf t) : Representation g.records g.caller.params t := by
  have h := slot sig i
  rw [read] at h
  cases h
  exact .inr ⟨_,by assumption⟩

private theorem slice (sig : Signature g) (read : g.ty i = .slice t) : Representation g.records g.caller.params t := by
  have h := slot sig i
  rw [read] at h
  cases t <;> first | exact .inl rfl | exact .inr ⟨false,h⟩

private theorem formed (sig : Signature g) (op_ : Noncall op) (claim : d ∈ usedBy g op) :
    d.1 ≠ Duty.object ∧ Representation g.records g.caller.params d.2 := by
  unfold usedBy at claim
  split at claim <;> try contradiction
  all_goals try exact (op_ _ _ _ _ rfl).elim
  all_goals (try split at claim) <;> try contradiction
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at claim
  all_goals first | subst d | rcases claim with rfl|rfl
  all_goals constructor
  all_goals try {intro bad;cases bad}
  all_goals first | exact (slot sig _).representation | exact referent (slot sig _) | (apply slice sig; assumption) | apply buf sig; assumption

private theorem reborrow (src : SlotType rs ps t) (chosen : BindsTypes (findDecl? rs Record.name) ps [] bs) :
    (t.subst bs).referent = (t.referent).subst bs := by
  cases t <;> simp only [Ty.referent,Ty.subst]
  rename_i n
  obtain ⟨v,hit,ok⟩ := chosen n src.representation.variable
  simp only [hit,Option.getD_some]
  cases ok <;> rfl

private theorem application_ {g h : Env} (sig : Signature g) (op_ : Noncall op)
    (chosen : BindsTypes (findDecl? g.records Record.name) g.caller.params [] bs)
    (slots : ∀ i, h.ty i = (g.ty i).subst bs) (claim : d ∈ usedBy g op) :
    (d.1,d.2.subst bs) ∈ usedBy h op := by
  have uses i := reborrow (slot sig i) chosen
  unfold usedBy at claim
  split at claim <;> try contradiction
  all_goals try exact (op_ _ _ _ _ rfl).elim
  all_goals try {cases List.mem_singleton.mp claim; simp [usedBy,slots,uses]}
  all_goals split at claim <;> try contradiction
  all_goals rename_i t ty
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at claim
  all_goals first | subst d | rcases claim with rfl|rfl
  all_goals simp [usedBy,slots,ty,Ty.subst]

private theorem renamed {f : ReadMap} (ty : f.Typed g.slots) (op : Op) :
    usedBy g (f.operation op) = usedBy g op := by
  cases op <;> try rfl
  case' scalar _ expr => cases expr <;> try rfl
  case' relateRefs rel _ _ _ => cases rel
  case' object op | host op | protocol op | bank op | destination op => cases op <;> try rfl
  all_goals simp only [ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,Id.run,
    pure_bind,usedBy,Vive.Core.Typing.Allocation.view ty.places]

theorem slot_type (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan) (i) :
    (env p q.decl plan).ty i = (Check.slotAt q.decl i).ty := by
  rw [←Check.indexedSlot]
  simp only [Env.ty,Env.slot,env,getElem!_def]
  cases q.decl.slots.toArray[i]? <;> rfl

theorem Authorized.operation (h : Authorized p i q) (ok : Vive.Core.check raw = .ok p) (hit : p.findProc? i.name = some q)
    (body_ : q.LocalBody) (visit : ProcFlow.Visited q.code pc) (read : q.code[pc]? = some (.step op y z))
    (no : Noncall op) (used : d ∈ usedBy (env p q.decl plan) op) (local_ : q.decl.params = [] → Valid p.records d.1 d.2) :
    Valid p.records d.1 (d.2.subst (q.decl.params.zip i.types)) := by
  have member := (findDecl?_member hit).1
  have sig := check_signatures ok _ member plan
  cases h.backing with
  | concrete empty => simpa [empty,Disposal.subst_empty] using local_ empty
  | shared r fulfilled =>
    obtain ⟨kind,rep⟩ := formed sig no used
    rcases Requirements.emits (ctx:=r.ctx) used with ⟨_,_,_,_,eq⟩|claim
    · exact (no _ _ _ _ eq).elim
    exact fulfilled.valid ok hit rep kind (r.emitted member body_ visit read claim)
  | @numbered safe _ _ target r rs mem view_ =>
    obtain ⟨f,ty,seen⟩ := view_.operation read no
    let targetEnv := env safe target.decl plan
    have slots (j) : targetEnv.ty j = ((env p q.decl plan).ty j).subst (q.decl.params.zip i.types) := by
      simp only [targetEnv,slot_type,view_.types]
    have claim := application_ sig no (h.applied.binds hit) slots used
    rw [←renamed (g:=targetEnv) ty] at claim
    have result := r.operation mem (view_.local_.mp body_) (view_.visible _ visit) seen claim
    simpa only [rs] using result

/-- Primitive operations that request a key, order, copy or bulk
    replacement have the corresponding permission at the concrete tuple. -/
theorem Authorized.immediate (h : Authorized p i q) (ok : Vive.Core.check raw = .ok p) (hit : p.findProc? i.name = some q)
    (body_ : q.LocalBody) (visit : ProcFlow.Visited q.code pc) (read : q.code[pc]? = some (.step op y z))
    (primitive : delayed op = false) (used : d ∈ usedBy (env p q.decl plan) op) :
    Valid p.records d.1 (d.2.subst (q.decl.params.zip i.types)) := by
  obtain ⟨_,made⟩ := check_bodies ok
  have no : Noncall op := by rintro _ _ _ _ rfl; cases primitive
  exact h.operation ok hit body_ visit read no used (fun _=>produced_permissions made (findDecl?_member hit).1 read primitive used)

end ViveProofs.Packages.Resolution
