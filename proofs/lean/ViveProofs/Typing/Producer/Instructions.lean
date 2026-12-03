-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Homes

/-! Source-backed local typing in the fragment with direct operand
    checks and live reaching definitions. The requirements inspect
    declarations, instructions and allocation metadata. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.AccessFacts (standard Guarded)
open Vacancies (PrincipalFacts)

def Readable (d : Proc) (op : Op) := standard op || match op with
  | .call .. => decide (Unrooted d) && d.childWindows.isEmpty
  | _ => false

private theorem modes (op_ : Readable d op) :
    standard op ∨ ∃ n ts args ws, op = .call n ts args ws ∧ Unrooted d ∧ d.childWindows = [] := by
  rcases Bool.or_eq_true_iff.mp op_ with one | call
  · exact .inl one
  split at call <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at call
  exact .inr ⟨_,_,_,_,rfl,call⟩

private theorem readable_map (d : Proc) (r : ReadMap) (raw : Op) : Readable d (r.operation raw) = Readable d raw := by
  simp only [Readable,Allocated.standard_eq]
  cases raw <;> try rfl
  all_goals rename_i v; cases v <;> rfl

def InspectedOp (g : Env) (op : Op) := Readable g.caller op && decide (HasOperands g op ∧ Guarded g op)

def Original (q : CheckedProc) := ∀ pc ∈ List.range q.code.size, SSA.original q.graph pc

instance : Decidable (Original q) := by unfold Original; infer_instance

/-- Formation of entry and written states, static operands, and the
    reaching definitions of coalesced reads. -/
def Inspectable (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  let g := env p q.decl plan
  FormedBody p q plan ∧ ExitNames q.decl ∧ Tracking g q.code ∧ NoPlaces g ∧ Homes g q ∧ Every q.code (InspectedOp g)

instance : Decidable (Inspectable p q plan) := by unfold Inspectable; infer_instance

private theorem standard_primitive (one : standard op) : primitive op := by
  unfold primitive
  split <;> first | contradiction | rfl

private theorem LinkedBody.unrooted (h : LinkedBody q) (one : standard op) {pc : Nat}
    (fetch : q.code[pc]? = some (.step op y n)) : Unrooted q.decl := by
  have op_ := h.2.2 _ _ _ _ fetch
  simp only [linkedOp,standard_primitive one,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at op_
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
  obtain ⟨_,_,legal⟩ := (formed.closed made links best).1 _ _ here
  have mode := modes one
  have roots : Unrooted q.decl := by
    rcases mode with simple_ | ⟨_,_,_,_,_,roots,_⟩
    · exact formed.1.unrooted simple_ fetch
    exact roots
  obtain ⟨raw,r,source,map_⟩ := homes.projection formed places tracking made links best here fetch
  have checked := made.recorded.inspection here source
  rw [roots.promoted made] at checked
  obtain ⟨out,ran⟩ := checked.accepted
  rw [legal_holders made.recorded.trace.configured (made.form_iff.mp legal)] at ran
  refine .step types ?_
  rw [roots.retired]
  have sep := map_.separates checked
  have ticket := map_.tickets
  rw [←map_.selected] at types guards ticket sep one ⊢
  rw [readable_map] at one
  rcases modes one with simple_ | ⟨name,ts,args,windows,rfl,_,none_⟩
  · exact Allocated.primitive_reads r simple_ ticket map_.slots map_.words (made.unplaced places) roots.locals
      (made.reuse legal) legal.1 made.ty types guards sep ran
  exact Allocated.call_reads links made roots none_ legal r map_.slots map_.words types guards sep ran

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
