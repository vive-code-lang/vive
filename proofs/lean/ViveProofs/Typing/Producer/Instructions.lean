-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Guards
import ViveProofs.Typing.Producer.Storage
import ViveProofs.Typing.Producer.GroupReads

/-! Source-backed local typing in the fragment with direct operand
    checks and live reaching definitions. The requirements inspect
    declarations, instructions and allocation metadata. -/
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

def InspectedOp (g : Env) (op : Op) := decide (HasOperands g op)

def Original (q : CheckedProc) := ∀ pc ∈ List.range q.code.size, SSA.original q.graph pc

instance : Decidable (Original q) := by unfold Original; infer_instance

/-- Formation of entry and written states, static operands, and the
    reaching definitions of coalesced reads. -/
def InspectedBody (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  let g := env p q.decl plan
  FormedBody p q plan ∧ ExitNames q.decl ∧ Tracking g q.code ∧ Homes g q ∧ Every q.code (InspectedOp g)

instance : Decidable (InspectedBody p q plan) := by unfold InspectedBody; infer_instance

/-- Standalone procedure premise. In a program, the existing structural
    permissions and declarations supply the second conjunct. -/
def Inspectable (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  InspectedBody p q plan ∧ PositionPermissions (env p q.decl plan) q.code

instance : Decidable (Inspectable p q plan) := by unfold Inspectable; infer_instance

private theorem direct_local (one : direct op) : Plain.localOp op := by
  unfold Plain.localOp
  split <;> first | contradiction | rfl

private theorem LinkedBody.backing (h : LinkedBody q support windows) (made : Issued q c t) (r : ReadMap) (one : direct op) {pc : Nat}
    (fetch : q.code[pc]? = some (.step (r.operation op) y n)) :
    Allocated.Backing c.scope (env p q.decl plan) op ∨ (¬Unrooted q.decl ∧ Check.Flow.Product.composite op) := by
  have ready := h.write ((Plain.local_eq r op).trans (direct_local one)) fetch
  by_cases roots : Unrooted q.decl
  · exact .inl (.inl roots.locals)
  rcases ready.resolve_left roots with creation | group_
  · exact .inl (.inr ⟨made.parents h.1,(direct_map r op).symm.trans creation.1,(backed_map r op) ▸ creation.backed⟩)
  exact .inr ⟨roots,by rwa [Check.Flow.Product.mapped] at group_⟩

def LocalAt (g : Env) (q : CheckedProc) (labels : Flow.AtPC) :=
  ∀ pc point ins, labels pc = some point → q.code[pc]? = some ins → Local g point ins

theorem FormedBody.guarded {pc : Nat} (form : FormedBody p q plan) (fetch : q.code[pc]? = some (.step op y n))
    (types : Shape (env p q.decl plan) op) : Guarded (env p q.decl plan) op := by
  apply Check.Flow.AccessFacts.guarded_of_opening types
  intro opening
  by_cases roots : Unrooted q.decl
  · exact .inl roots.locals
  have group_ : Check.Flow.Product.composite op := by split at opening <;> first | contradiction | rfl
  exact .inr ((form.aggregate fetch) roots group_).1

theorem Inspectable.checked (ok : Inspectable p q plan) (made : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    LocalAt (env p q.decl plan) q (assignment facts t) := by
  obtain ⟨⟨formed,exits,tracking,homes,ops⟩,secure,allowed⟩ := ok
  have operands_ : PositionOperands (env p q.decl plan) q.code := by
    intro pc op y n at_
    exact ⟨of_decide_eq_true (ops pc op y n at_),of_decide_eq_true (allowed pc op y n at_)⟩
  intro pc pt ins hit fetch
  cases ins
  case fault => exact .fault
  case jump => exact .jump
  case ret side => exact .ret (formed.returns exits made hit fetch)
  rename_i op y n
  have types : HasOperands (env p q.decl plan) op := of_decide_eq_true (ops pc op y n fetch)
  have guards := formed.guarded fetch types.1
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨raw,r,source,map_⟩ := homes.projection formed tracking made links best here fetch
  have same := map_.selected
  subst op
  have original := (formed.closed made links best).1 _ _ here
  have ready := formed.ready original fetch
  have legal := ready.formed original.legal
  have checked := made.recorded.inspection here source
  rw [made.retired ready] at checked
  obtain ⟨out,ran⟩ := checked.accepted
  rw [legal_holders made.recorded.trace.configured (made.form_iff.mp legal)] at ran
  refine .step types ?_
  have sep := map_.separates checked
  have ticket := map_.tickets
  by_cases valid : raw = .bank .cleanup
  · subst raw
    have width := legal.1.trans (made.length (p:=p) (plan:=plan))
    exact Check.Flow.Cleanup.reads (made.releases (formed.1.retained fetch)) width ran sep
  rcases modes valid with simple_ | ⟨name,ts,args,windows,rfl⟩
  · rcases formed.1.backing (p:=p) (plan:=plan) made r simple_ fetch with roots | ⟨named,one⟩
    · exact Allocated.direct_reads r simple_ map_.output ticket map_.slots map_.words (made.products links.records).places roots
        (made.reuse legal) legal.1 made.ty types guards sep ran
    rw [Check.Flow.Product.locations r one] at fetch guards sep ran ⊢
    have stays := (stationary_composite (d:=q.decl) one).retired (p:=p) (plan:=plan) (f:=row.live)
    simp only [view,stays] at sep ran ⊢
    exact formed.group_reads made links best here fetch named one homes.1.descriptors secure operands_ guards sep ran
  exact Allocated.call_reads links made formed.1.1 legal r map_.slots map_.words types guards sep ran

def LocallyTyped (g : Env) (q : CheckedProc) := ∃ a, Reports g q a ∧ LocalAt g q a

theorem Published.instructions (src : Published p) (mem : q ∈ p.procs) (impl : body q) (syntax_ : Inspectable p q plan) :
    LocallyTyped (env p q.decl plan) q := by
  obtain ⟨_,_,sent,links⟩ := src q mem impl
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  exact ⟨_,syntax_.1.1.reports sent links best,syntax_.checked sent links best⟩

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
