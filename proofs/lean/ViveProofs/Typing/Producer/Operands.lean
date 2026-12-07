-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Allocated
import Vive.Core.Check.OperandTypes.Resolve
import Vive.Core.Check.OperandTypes.Permissions
import ViveProofs.Typing.Producer.Entry
import ViveProofs.Typing.Producer.Calls
import Vive.Core.Check.Flow.Inspection
import ViveProofs.Typing.Producer.Lifetimes

/-! The resolver’s lexical namespace, the fresh partition slots and
    the final visible frame have the same types at each slot number.
    A ticket’s named source follows the visible origin lookup. -/
namespace ViveProofs.Typing.Producer
attribute [local irreducible] Vive.Core.Admission.CallScope.apply
open Vive.Core Vive.Core.Check Vive.Core.Typing Diagnostics.Sites
open OperandScope (Resolved)
variable {o : Admission.Origin} {s : Path o} {g : Env}

structure Qualified (g : Env) (op : Op) : Prop where
  resolved : Resolved g op
  immediate : OperandScope.Immediate g op

theorem Qualified.copies (h : Qualified g op) : OperandScope.Copies g op := h.immediate.copies

theorem Qualified.remap {r : ReadMap} (h : Qualified g op) (ty : r.Typed g.slots) : Qualified g (r.operation op) :=
  ⟨h.resolved.remap ty,h.immediate.remap ty⟩

private theorem slot_layout (made : o.Frame q s.candidate) :
    Admission.layout q.decl = Admission.layout s.resolver.input := made.layout s.read

private theorem arity (made : o.Frame q s.candidate) (impl : body q) :
    s.resolver.input.args.length = q.decl.args.length := by
  have eq := congrArg (fun d : Proc => d.args.length) (made.visible s.read impl)
  change (ValueInputs.bodyScope q.decl).args.length = s.resolver.input.args.length at eq
  simpa using eq.symm

private theorem caller (made : o.Frame q s.candidate) (impl : body q) : s.resolver.input.layoutSite = q.decl.layoutSite := by
  have eq := congrArg Proc.layoutSite (made.visible s.read impl)
  have project (d : Proc) : (Admission.frameDecl d).layoutSite = d.layoutSite := rfl
  simp only [project] at eq
  change (ValueInputs.bodyScope q.decl).layoutSite = s.resolver.input.layoutSite at eq
  rw [←eq]
  unfold ValueInputs.bodyScope
  split <;> rfl

private theorem scope_names (made : o.Frame q s.candidate) (impl : body q) :
    Check.names s.resolver.input = Check.names (ValueInputs.bodyScope q.decl) := by
  have eq := congrArg Check.names (made.visible s.read impl)
  simp only [Check.names,Admission.frameDecl_names] at eq
  exact eq.symm

private theorem width (made : o.Frame q s.candidate) : s.resolver.input.slots.length = (env p q.decl plan).slots.size :=
  (Admission.layout_size (slot_layout made)).symm

private theorem matchedScope (made : o.Frame q s.candidate) (impl : body q) :
    s.resolver.operands.Matched (env p q.decl plan) := by
  apply OperandScope.matching (width made) (arity made impl)
  · intro i
    rw [Env.ty,slot_eq]
    exact (Admission.layout_ty (slot_layout made) i).symm
  intro i
  rw [slot_eq]
  simpa using congrArg Slot.origins (Admission.layout_home (slot_layout made) i).symm

private theorem root_named {slot : Slot} (exact_ : slot.exactRoot? = some n) : n ∈ slot.roots := by
  cases root : slot.origins <;> simp [Slot.exactRoot?,root] at exact_
  rename_i claim
  cases claim <;> simp_all [LoanOrigin.exact?,Slot.roots,LoanOrigin.roots]

private theorem tickets (made : o.Frame q s.candidate) (impl : body q) (names : Names q.decl) :
    s.resolver.operands.RootNames (env p q.decl plan) := by
  intro n i j hit root
  let m := matchedScope (p:=p) (plan:=plan) made impl
  have hi := (m.index hit).1
  change i < q.decl.slots.length at hi
  rw [Slot.exactRoot?,m.origins,slot_eq] at root
  change q.decl.slots[j]!.exactRoot? = some n at root
  have bound : j < q.decl.slots.length := by
    by_cases bad : j < q.decl.slots.length
    · exact bad
    rw [getElem!_neg q.decl.slots j bad] at root
    contradiction
  have mem : q.decl.slots[j]! ∈ q.decl.slots := by
    rw [getElem!_pos q.decl.slots j bound]
    exact List.getElem_mem _
  have lookup := names _ mem n (root_named root)
  have located := ((slotIndex_iff s.resolver.input n i).mp ((OperandScope.index_iff _ _ _).mp hit)).2
  change i = (Check.names s.resolver.input).idxOf n at located
  rw [scope_names made impl,lookup] at located
  have exists_ : n ∈ Check.names q.decl := by
    by_cases bad : n ∈ Check.names q.decl
    · exact bad
    rw [List.idxOf_eq_length bad] at located
    simp only [Check.names,List.length_map] at located
    omega
  have pub := (slotIndex_iff q.decl n i).mpr ⟨exists_,located⟩
  obtain ⟨slot,cell,name_⟩ := OperandScope.located _ ((OperandScope.index_iff _ _ _).mpr pub)
  rw [slot_eq,slot_eq,root]
  simp [getElem!_def,cell,name_]

private theorem primitive (ok : o.Produces input mode excluded p) (made : o.Frame q s.candidate) (impl : body q)
    (names : Names q.decl) (hit : CoreSyntax.Decode.Primitive s.resolver.program s.resolver.operands words op types table) :
    Qualified (env p q.decl plan) op := by
  have m := matchedScope (p:=p) (plan:=plan) made impl
  cases table
  · change resolveTypedOp _ _ words types = .ok op at hit
    by_cases query : CoreSyntax.Decode.Layout words
    · obtain ⟨tag,dst,arg,rfl⟩ := query
      obtain ⟨_,_,_,_,_,_,_,_,picked,rfl⟩ := (CoreSyntax.Decode.layout_iff tag).mp hit
      obtain ⟨bound,ty⟩ := m.typed picked
      exact ⟨.inl (OperandScope.operands ty ⟨⟨True.intro,bound⟩,True.intro⟩),True.intro⟩
    rw [CoreSyntax.Decode.ordinary query] at hit
    have lookup : SameLookup o.source.records p.records := by rw [ok.records]; exact ok.lookup
    have source := m.resolve (p := o.source) (words := words) (tickets made impl names) (width made) (caller made impl) lookup
    have direct := m.immediate (p:=o.source) (words:=words) lookup
    unfold Result.Ensures at source direct
    exact ⟨source _ hit,direct _ hit⟩
  obtain ⟨_,_,_,_,picked,rfl⟩ := hit
  obtain ⟨bound,ty⟩ := m.typed picked
  exact ⟨.inl (OperandScope.operands ty ⟨True.intro,bound⟩),True.intro⟩

private theorem choice (flow : CoreSyntax.Decode.Control label words (.step op y n)) : op = .choice := by
  cases flow; rfl

private theorem lexical (ok : o.Produces input mode excluded p) (made : o.Frame q s.candidate) (impl : body q)
    (names : Names q.decl) {pc : Nat}
    (hit : s.code[pc]? = some (.step op y n)) : Qualified (env p q.decl plan) op := by
  obtain ⟨bound,here⟩ := Array.getElem?_eq_some_iff.mp hit
  have issue := (s.decoded.row pc bound).1
  rw [here] at issue
  change CoreSyntax.Decode.Resolution _ _ _ _ _ _ ((o.scope.apply s.prepared).callAt pc) _ at issue
  rw [Admission.CallScope.callAt] at issue
  cases result : s.prepared.callAt pc <;> rw [result] at issue
  · rcases issue with control | ⟨_,_,_,_,_,typed,_,_,_,eq⟩
    · rw [choice control]
      exact ⟨.inl (OperandScope.operands True.intro True.intro),True.intro⟩
    cases eq
    exact primitive ok made impl names typed
  rename_i pair_
  obtain ⟨chosen,edge⟩ := pair_
  obtain ⟨_,_,_,eq⟩ := issue
  cases eq
  refine ⟨.inl (prepared_call ok s made result),?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_⟩ := (prepared_origin (plan:=plan) ok s made result).signature
  exact True.intro

theorem frame_body (made : o.Frame q s.candidate) : body q := by
  have eq := (made.external s.read).trans s.interpreted
  unfold body
  cases native : q.decl.nativeLeaf <;> cases meth : q.decl.isMethod <;> simp [native,meth] at *

theorem raw_operands (ok : o.Produces input mode excluded p) (made : o.Frame q s.candidate) {pc : Nat}
    (hit : s.candidate.code[pc]? = some (.step op y n)) : Qualified (env p q.decl plan) op := by
  have names : Names q.decl := (made.scopeNames ok s.member s.read).origins
  have impl := frame_body made
  have lenders : s.lenders (env p q.decl plan) := by
    intro i target root yes no op got loan
    rcases (lexical ok made impl names got).resolved with done | pending
    · exact done
    unfold Operation.lend? at loan
    split at loan <;> contradiction
  have row : pc < s.candidate.decl.body.size := by rw [←s.candidateWidth]; exact (Array.getElem?_eq_some_iff.mp hit).1
  have origin := s.route (get hit (getElem?_pos _ pc row))
  rcases origin.generated ok made lenders with valid | ⟨_,_,_,h⟩
  · exact ⟨.inl valid.1,valid.2⟩
  exact lexical ok made impl names h

/-- The production source check supplies a typing derivation or
    a deferred operation with its actual operand bounds at every PC.
    Immediate copy, comparison and bulk permissions hold everywhere. -/
def ResolvedCode (g : Env) (code : Array Instr) := ∀ {pc : Nat} {op y n}, code[pc]? = some (.step op y n) → Qualified g op

theorem candidate_operands (ok : o.Produces input mode excluded p) (member : d ∈ o.source.procs)
    (run : Admission.resolveBody o.source o.scope o.raw.methods d = .ok b) (made : o.Frame q (o.candidate b)) :
    ResolvedCode (env p q.decl plan) (o.candidate b).code := by
  intro pc op yes no hit
  rcases resolvedPath member run with ⟨empty,_⟩ | ⟨s,rfl⟩
  · simp [empty] at hit
  exact raw_operands ok made hit

theorem Issued.operands_at {pc : Nat} (made : Issued q c t) (supplied : ResolvedCode (env p q.decl plan) c.code)
    (here : t pc = some row) (source : c.code[pc]? = some (.step op y n)) : HasOperands (env p q.decl plan) op := by
  obtain ⟨out,ran⟩ := (made.recorded.inspection here source).accepted
  exact (supplied source).resolved.check (fun i => (made.ty i).symm) made.args ran

theorem produced_operands (ok : o.Produces input mode excluded p) (member : q ∈ p.procs) (impl : body q) :
    ∃ c t, Issued q c t ∧ ∀ plan, ResolvedCode (env p q.decl plan) c.code := by
  obtain ⟨_,decl,_,t,run,frame,issued_⟩ := emitted_frame ok member impl
  exact ⟨_,_,issued_,fun _ => candidate_operands ok decl run frame⟩

theorem check_operands (ran : Vive.Core.check input = .ok p) (member : q ∈ p.procs) (impl : body q) :
    ∃ c t, Issued q c t ∧ ∀ plan, ResolvedCode (env p q.decl plan) c.code := by
  obtain ⟨_,origin⟩ := check_bodies ran
  exact produced_operands origin member impl

theorem recheck_operands {image : KeyLower.ConcreteImage} (ran : image.recheck = .ok p) (member : q ∈ p.procs) (impl : body q) :
    ∃ c t, Issued q c t ∧ ∀ plan, ResolvedCode (env p q.decl plan) c.code := by
  obtain ⟨_,origin⟩ := image.recheck_bodies ran
  exact produced_operands origin member impl

theorem Issued.resolved (made : Issued q c t) (known : ResolvedCode (env p q.decl plan) c.code) :
    ResolvedCode (env p q.decl plan) q.code := by
  intro pc op y n target
  obtain ⟨r,typed,same⟩ := made.physical pc
  obtain ⟨orig,source,rfl⟩ := ReadMap.original same target
  exact (known source).remap typed

theorem produced_operator (ok : o.Produces input mode excluded p) (member : q ∈ p.procs) {pc : Nat}
    (hit : q.code[pc]? = some (.step op y n)) : Qualified (env p q.decl plan) op := by
  obtain ⟨s,made⟩ := path ok member hit
  obtain ⟨c,t,sent,known⟩ := produced_operands ok member (frame_body made)
  exact sent.resolved (known plan) hit

theorem produced_permissions (ok : o.Produces input mode excluded p) (member : q ∈ p.procs) {pc : Nat}
    (hit : q.code[pc]? = some (.step op y n)) (plain : OperandScope.delayed op = false)
    (claim : k ∈ usedBy (env p q.decl plan) op) : Requirements.Valid p.records k.1 k.2 :=
  (produced_operator (plan:=plan) ok member hit).immediate.used plain claim

theorem Issued.checked_operand {pc : Nat} (made : Issued q c t) (known : ResolvedCode (env p q.decl plan) c.code)
    (source : c.code[pc]? = some (.step raw y n)) (target : q.code[pc]? = some (.step op y n))
    (ran : transfer c.scope pc held before raw = .ok out) : HasOperands (env p q.decl plan) op := by
  obtain ⟨r,typed,same⟩ := made.physical pc
  rw [source,target] at same
  cases same
  exact ((known source).resolved.check (fun i => (made.ty i).symm) made.args ran).remap typed

theorem Issued.allocated_operand {pc : Nat} (made : Issued q c t) (known : ResolvedCode (env p q.decl plan) c.code)
    (here : t pc = some row) (target : q.code[pc]? = some (.step op y n)) : HasOperands (env p q.decl plan) op := by
  obtain ⟨_,_,same⟩ := made.physical pc
  obtain ⟨orig,source,_⟩ := ReadMap.original same target
  obtain ⟨out,ran⟩ := (made.recorded.inspection here source).accepted
  exact made.checked_operand known source target ran

def AllocatedTypes (g : Env) (q : CheckedProc) (c : Check.Flow.Config) :=
  ResolvedCode g q.code ∧ ∀ {pc op y n}, Check.Flow.Reaches c pc → q.code[pc]? = some (.step op y n) → HasOperands g op

theorem Issued.allocated_types (made : Issued q c t) (known : ResolvedCode (env p q.decl plan) c.code) :
    AllocatedTypes (env p q.decl plan) q c := by
  refine ⟨made.resolved known,?_⟩
  intro pc op y n active target
  obtain ⟨_,row⟩ := Option.isSome_iff_exists.mp ((made.recorded.active _).mpr active)
  exact made.allocated_operand known row target

/-- All primitive, generated and call operands of every reached
    instruction in the graph returned by ordinary admission have the
    types required by the declarative rules. The site predicate
    uses the edges followed by the production source worklist. -/
theorem check_allocated (ran : Vive.Core.check input = .ok p) (member : q ∈ p.procs) (impl : body q) :
    ∃ c t, Issued q c t ∧ ∀ plan, AllocatedTypes (env p q.decl plan) q c := by
  obtain ⟨c,t,made,ok⟩ := check_operands ran member impl
  exact ⟨c,t,made,fun plan => made.allocated_types (ok plan)⟩

theorem recheck_allocated {image : KeyLower.ConcreteImage} (ran : image.recheck = .ok p) (member : q ∈ p.procs)
    (impl : body q) : ∃ c t, Issued q c t ∧ ∀ plan, AllocatedTypes (env p q.decl plan) q c := by
  obtain ⟨c,t,made,ok⟩ := recheck_operands ran member impl
  exact ⟨c,t,made,fun plan => made.allocated_types (ok plan)⟩

end ViveProofs.Typing.Producer
