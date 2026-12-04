-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Guards
import ViveProofs.Typing.Producer.Storage
import ViveProofs.Typing.Producer.GroupReads

/-! Source-backed local typing. Operand roles and types come from
    resolution, the actual transfer and typed SSA allocation. The
    reaching definitions supply physical read availability. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.AccessFacts (Guarded)
open Allocated (direct)
open Vacancies (PrincipalFacts)

private theorem modes (plain : op ≠ .bank .cleanup) :
    direct op ∨ ∃ n ts args ws, op = .call n ts args ws := by
  cases op <;> try exact .inl rfl
  case call => exact .inr ⟨_,_,_,_,rfl⟩
  all_goals rename_i inner; cases inner <;> first | contradiction | exact .inl rfl

def Original (q : CheckedProc) := ∀ pc ∈ List.range q.code.size, SSA.original q.graph pc

instance : Decidable (Original q) := by unfold Original; infer_instance

/-- Policy, placement and availability for coalesced reads. -/
def InspectedBody (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  let g := env p q.decl plan
  Linked p q plan ∧ Tracking g q.code ∧ Homes g q

instance : Decidable (InspectedBody p q plan) := by unfold InspectedBody; infer_instance

/-- Physical storage and active mutable descriptor tracking. -/
def Storage (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := CallFrame.infer p) :=
  let g := env p q.decl plan
  Tracking g q.code ∧ Homes g q

instance : Decidable (Storage p q plan) := by unfold Storage; infer_instance

theorem Storage.inspected (h : Storage p q) : InspectedBody p q (CallFrame.infer p) :=
  ⟨FramePolicy.inferred p q,h⟩

theorem InspectedBody.storage (h : InspectedBody p q plan) : Storage p q plan := h.2

/-- Standalone procedure premise. In a program, the existing structural
    permissions and declarations supply the aggregate and position claims. -/
def Inspectable (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  InspectedBody p q plan ∧ AggregateBody (env p q.decl plan) q.code ∧ PositionPermissions (env p q.decl plan) q.code

instance : Decidable (Inspectable p q plan) := by unfold Inspectable; infer_instance

theorem Inspectable.formed (ok : Inspectable p q plan) : FormedBody p q plan := ⟨ok.1.1,ok.2.1⟩

private theorem direct_local (one : direct op) : Plain.localOp op := by
  unfold Plain.localOp
  split <;> first | contradiction | rfl

private theorem Links.backing (links : Links p q c) (made : Issued q c t) (r : ReadMap) (one : direct op)
    (types : HasOperands (env p q.decl plan) (r.operation op)) :
    Allocated.Backing c.scope (env p q.decl plan) op ∨ (¬Unrooted q.decl ∧ Check.Flow.Product.composite op) := by
  by_cases roots : Unrooted q.decl
  · exact .inl (.inl roots.locals)
  rcases Check.Flow.Creation.direct_or_product (direct_local one) with result | group_
  · have backs := Check.Flow.Creation.backed (links.scope plan) types
    rw [backed_map] at backs
    exact .inl (.inr ⟨made.parents links.origins,result,backs⟩)
  exact .inr ⟨roots,group_⟩

def LocalAt (g : Env) (q : CheckedProc) (labels : Flow.AtPC) :=
  ∀ pc point ins, labels pc = some point → q.code[pc]? = some ins → Local g point ins

theorem FormedBody.guarded {pc : Nat} (form : FormedBody p q plan) (made : Issued q c t) (links : Links p q c)
    (fetch : q.code[pc]? = some (.step op y n))
    (types : Shape (env p q.decl plan) op) : Guarded (env p q.decl plan) op := by
  apply Check.Flow.AccessFacts.guarded_of_opening types
  intro opening
  by_cases roots : Unrooted q.decl
  · exact .inl roots.locals
  have group_ : Check.Flow.Product.composite op := by split at opening <;> first | contradiction | rfl
  exact .inr ((form.aggregate made links fetch) roots group_).1

theorem Inspectable.checked (ok : Inspectable p q plan) (made : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    LocalAt (env p q.decl plan) q (assignment facts t) := by
  have formed := ok.formed
  obtain ⟨⟨_,tracking,homes⟩,_,secure,allowed⟩ := ok
  intro pc pt ins hit fetch
  cases ins
  case fault => exact .fault
  case jump => exact .jump
  case ret side => exact .ret (links.returns made hit fetch)
  rename_i op y n
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  have types := made.allocated_operand (links.operands plan) here fetch
  have guards := formed.guarded made links fetch types.1
  obtain ⟨raw,r,source,map_⟩ := homes.projection formed tracking made links best here fetch
  have same := map_.selected
  subst op
  have original := (formed.closed made links best).1 _ _ here
  have ready := formed.ready original fetch
  have legal := ready.formed original.legal
  have checked := made.recorded.inspection here source
  have observed := Check.Flow.Retirement.observed (made.recorded.checked _ _ here) source
  rw [made.retired (p:=p) (plan:=plan) (r:=r) observed] at checked
  obtain ⟨out,ran⟩ := checked.accepted
  rw [legal_holders made.recorded.trace.configured (made.form_iff.mp legal)] at ran
  refine .step types ?_ (made.retirable observed)
  have sep := map_.separates checked
  have ticket := map_.tickets
  by_cases valid : raw = .bank .cleanup
  · subst raw
    have width := legal.1.trans (made.length (p:=p) (plan:=plan))
    exact Check.Flow.Cleanup.reads (made.releases links.retained) width ran sep
  rcases modes valid with simple_ | ⟨name,ts,args,windows,rfl⟩
  · rcases links.backing made r simple_ types with roots | ⟨named,one⟩
    · exact Allocated.direct_reads r simple_ map_.output ticket map_.slots map_.words (made.products links.records).places roots
        (made.reuse legal) legal.1 made.ty types guards sep ran
    rw [Check.Flow.Product.locations r one] at fetch guards sep ran ⊢
    have stays := (stationary_composite (d:=q.decl) one).retired (p:=p) (plan:=plan) (f:=row.live)
    simp only [view,stays] at sep ran ⊢
    exact formed.group_reads made links best here fetch named one homes.1.descriptors secure allowed guards sep ran
  exact Allocated.call_reads links made links.origins legal r map_.slots map_.words types guards sep ran

def LocallyTyped (g : Env) (q : CheckedProc) := ∃ a, Reports g q a ∧ LocalAt g q a

theorem Published.instructions (src : Published p) (mem : q ∈ p.procs) (impl : body q) (syntax_ : Inspectable p q plan) :
    LocallyTyped (env p q.decl plan) q := by
  obtain ⟨_,_,sent,links⟩ := src q mem impl
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  exact ⟨_,syntax_.formed.reports sent links best,syntax_.checked sent links best⟩

theorem check_instructions (src : Vive.Core.check input = .ok p) (mem : q ∈ p.procs)
    (impl : body q) (syntax_ : Inspectable p q plan) : LocallyTyped (env p q.decl plan) q :=
  (check_published src).instructions mem impl syntax_

theorem recheck_instructions {image : KeyLower.ConcreteImage} (src : image.recheck = .ok p) (mem : q ∈ p.procs)
    (impl : body q) (syntax_ : Inspectable p q plan) : LocallyTyped (env p q.decl plan) q :=
  (recheck_published src).instructions mem impl syntax_

theorem files_instructions (src : Vive.Compiler.fromFiles files configure = .ok p) (mem : q ∈ p.procs)
    (impl : body q) (syntax_ : Inspectable p q plan) : LocallyTyped (env p q.decl plan) q :=
  (files_published src).instructions mem impl syntax_

end ViveProofs.Typing.Producer
