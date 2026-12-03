-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Scopes

/-! Source-backed local typing in the fragment with direct operand
    checks and preserved read homes. The requirements here inspect
    declarations, instructions and allocation metadata. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.AccessFacts (simple Guarded)
open Vacancies (PrincipalFacts)

def InspectedOp (g : Env) (op : Op) := simple op && decide (HasOperands g op ∧ Guarded g op)

def Original (q : CheckedProc) := ∀ pc ∈ List.range q.code.size, SSA.original q.graph pc

instance : Decidable (Original q) := by unfold Original; infer_instance

/-- Formation of entry and written states, static operands, and the
    source identity of each selected storage home. -/
def Inspectable (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  let g := env p q.decl plan
  FormedBody p q plan ∧ ExitNames q.decl ∧ WindowIndex g ∧ NoPlaces g ∧ Original q ∧ Every q.code (InspectedOp g)

instance : Decidable (Inspectable p q plan) := by unfold Inspectable; infer_instance

private theorem simple_primitive (one : simple op) : primitive op := by
  unfold primitive
  split <;> first | contradiction | rfl

private theorem LinkedBody.unrooted (h : LinkedBody q) (one : simple op) {pc : Nat}
    (fetch : q.code[pc]? = some (.step op y n)) : Unrooted q.decl := by
  have op_ := h.2.2 _ _ _ _ fetch
  simp only [linkedOp,simple_primitive one,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at op_
  exact op_.1.1

def LocalAt (g : Env) (q : CheckedProc) (labels : Flow.AtPC) :=
  ∀ pc point ins, labels pc = some point → q.code[pc]? = some ins → Local g point ins

theorem Inspectable.checked (ok : Inspectable p q plan) (made : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    LocalAt (env p q.decl plan) q (assignment facts t) := by
  obtain ⟨formed,exits,tracking,places,homes,ops⟩ := ok
  intro pc pt ins hit fetch
  cases ins
  case fault => exact .fault
  case jump => exact .jump
  case ret side => exact .ret (formed.returns exits made hit fetch)
  rename_i op y n
  have op_ := ops pc op y n fetch
  simp only [InspectedOp,Bool.and_eq_true,decide_eq_true_eq] at op_
  obtain ⟨one,types,guards⟩ := op_
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨bound,_,legal⟩ := (formed.closed made links best).1 _ _ here
  have roots := formed.1.unrooted one fetch
  have source := (made.original (homes pc (List.mem_range.mpr bound))).symm.trans fetch
  have checked := made.recorded.inspection here source
  rw [roots.promoted made] at checked
  obtain ⟨out,ran⟩ := checked.accepted
  rw [legal_holders made.recorded.trace.configured (made.form_iff.mp legal)] at ran
  refine .step types ?_
  rw [roots.retired]
  exact Check.Flow.AccessFacts.reads ran one roots.locals (made.reuse legal) legal.1 made.ty types guards
    (made.separates tracking places legal.1 checked)

def LocallyTyped (g : Env) (q : CheckedProc) := ∃ a, Reports g q a ∧ LocalAt g q a

theorem Published.instructions (src : Published p) (mem : q ∈ p.procs) (impl : body q) (syntax_ : Inspectable p q plan) :
    LocallyTyped (env p q.decl plan) q := by
  obtain ⟨_,_,sent,links⟩ := src q mem impl
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  exact ⟨_,syntax_.1.reports sent links best,syntax_.checked sent links best⟩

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
