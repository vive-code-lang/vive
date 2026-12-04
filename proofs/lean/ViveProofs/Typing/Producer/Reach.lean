-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Links

/-! The sites expanded by the actual compiler are exactly those
    selected by the principal vacancy facts on its published graph.
    This holds before any declarative slot assignment is supplied. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing Vive.Analysis
open Check.Flow (Reaches targets enabled)
open Vacancies (PrincipalFacts)

private theorem destinations (op : Op) :
    (∃ t, (dst,t) ∈ Vacancies.transfer g pc f (.step op y n)) ↔ dst = y ∨ feasible g pc f op ∧ dst = n := by
  rw [feasible,←VacantSuffix.effect_possible]
  cases can : g.caller.mayRefuse g.withoutErr pc op <;>
    cases value : VacantSuffix.effect f false op g.plan <;> simp [Vacancies.transfer,VacantSuffix.outcomes,can,value,exists_or]

private theorem within (safe : ControlFlow.Within size ins) (edge : (dst,t) ∈ Vacancies.transfer g pc f ins) : dst < size := by
  cases ins with
  | step op y n =>
    rcases destinations op |>.mp ⟨_,edge⟩ with eq | ⟨_,eq⟩
    · exact eq ▸ safe.1
    exact eq ▸ safe.2
  | jump k => exact (Prod.mk.inj (List.mem_singleton.mp edge)).1 ▸ safe
  | ret | fault => contradiction

theorem principal_facts (g : Env) (ok : ControlFlow.Graph code) : ∃ a, PrincipalFacts g code a := by
  have top : Vacancies.Solution g code (fun _ => some none) := by
    refine ⟨fun _ => ⟨none,rfl,.inl rfl⟩,?_⟩
    intro pc f _ k v edge
    unfold Flat.edges at edge
    split at edge <;> try contradiction
    rename_i ins fetch
    exact ⟨within (ok.edges _ (Array.mem_of_getElem? fetch)) edge, none, rfl, .inl rfl⟩
  obtain ⟨_,hit,_⟩ := Flat.solve_finer VacantSuffix.outcomes_monotone top ok.entry
  exact ⟨_,Flat.principal VacantSuffix.outcomes_monotone hit⟩

private theorem mapWithin (r : ReadMap) (ins : Instr) :
    ControlFlow.Within n (r.instruction ins) = ControlFlow.Within n ins := by cases ins <;> rfl

private theorem enabled_inside (safe : ControlFlow.Within size ins) (mem : k ∈ enabled c pc ins) : k < size := by
  cases ins with
  | step op y n =>
    cases flag : c.possible pc op <;> simp [enabled,flag] at mem
    · exact mem ▸ safe.1
    exact mem.elim (fun eq => eq ▸ safe.2) (fun eq => eq ▸ safe.1)
  | jump dst => exact List.mem_singleton.mp mem ▸ safe
  | ret | fault => contradiction

theorem Links.bounded (h : Links p q c) (sent : Issued q c t) : Check.Flow.InRange c := by
  intro pc path
  induction path with
  | entry => exact sent.graph.size ▸ h.graph.entry
  | @step old k prev edge bound =>
    apply enabled_inside (mem := edge)
    obtain ⟨r,eq⟩ := sent.graph old
    rw [getElem?_pos c.code _ bound] at eq
    have ok := h.graph.edges _ (Array.mem_of_getElem? eq)
    rw [mapWithin,sent.graph.size] at ok
    rwa [getElem!_pos c.code _ bound]

theorem Links.visited (h : Links p q c) (sent : Issued q c t) (path : Reaches c pc) : ProcFlow.Visited q.code pc := by
  induction path with
  | entry => exact .entry
  | @step i k prev edge seen =>
    have bound := h.bounded sent prev
    obtain ⟨r,eq⟩ := sent.graph i
    rw [getElem?_pos c.code _ bound] at eq
    simp only [Option.map] at eq
    apply seen.edge eq
    rw [Allocation.successors_eq]
    simp only [Check.Flow.targets,getElem!_pos c.code i bound] at edge
    have possible : ∀ op, c.possible i op → op.canTakeFailure := by
      intro op can
      obtain ⟨pre,ok,_⟩ := h.policy
      rw [ok] at can
      have yes := (Bool.and_eq_true_iff.mp can).1
      unfold Proc.mayRefuse at yes
      split at yes <;> first | rfl | assumption
    exact List.mem_reverse.mp ((Check.Flow.enabled_targets c i _ possible).subset edge)

theorem Links.targets (h : Links p q c) (sent : Issued q c t) (stable : StablePolicy q.code (supported p q plan))
    (best : PrincipalFacts (env p q.decl plan) q.code a) (hit : a pc = some f) (bound : pc < q.code.size) :
    k ∈ Check.Flow.targets c pc ↔ ∃ t, (k,t) ∈ Flat.edges (Vacancies.transfer (env p q.decl plan)) q.code pc f := by
  obtain ⟨r,eq⟩ := sent.graph pc
  have fetch := getElem?_pos c.code pc (sent.graph.size ▸ bound)
  rw [fetch] at eq
  simp only [Option.map] at eq
  unfold Check.Flow.targets Flat.edges
  rw [getElem!_pos c.code pc (sent.graph.size ▸ bound),eq]
  cases raw : c.code[pc]'(sent.graph.size ▸ bound)
  case step op y n =>
    rw [raw] at fetch eq
    have same := h.feasible sent stable best hit r fetch eq
    simp only [ReadMap.instruction,destinations,enabled,same]
    cases allowed : Producer.feasible (env p q.decl plan) pc f (r.operation op) <;> simp [allowed,or_comm]
  all_goals simp [enabled,ReadMap.instruction,Vacancies.transfer,VacantSuffix.outcomes]

theorem Links.reaches (h : Links p q c) (sent : Issued q c t) (stable : StablePolicy q.code (supported p q plan))
    (best : PrincipalFacts (env p q.decl plan) q.code a) (path : Reaches c pc) : pc < q.code.size ∧ (a pc).isSome := by
  induction path with
  | entry =>
    obtain ⟨f,at_,_⟩ := best.1.entry h.graph.entry
    exact ⟨h.graph.entry,by simp [at_]⟩
  | step walk edge ih =>
    obtain ⟨f,at_⟩ := Option.isSome_iff_exists.mp ih.2
    obtain ⟨v,next⟩ := (h.targets sent stable best at_ ih.1).mp edge
    obtain ⟨bound,_,here,_⟩ := best.1.next _ _ at_ _ _ next
    exact ⟨bound,by simp [here]⟩

theorem Links.active_iff (h : Links p q c) (sent : Issued q c t) (stable : StablePolicy q.code (supported p q plan))
    (best : PrincipalFacts (env p q.decl plan) q.code a) (inside : pc < q.code.size) :
    (t pc).isSome ↔ (a pc).isSome := by
  classical
  rw [sent.recorded.active]
  refine ⟨fun path => (h.reaches sent stable best path).2,?_⟩
  let filtered := fun i => if Reaches c i then a i else none
  have valid : Vacancies.Solution (env p q.decl plan) q.code filtered := by
    constructor
    · intro nonempty
      obtain ⟨_,found,ok⟩ := best.1.entry nonempty
      exact ⟨_,by simp only [filtered,if_pos Reaches.entry,found],ok⟩
    intro i f step k v edge
    unfold filtered at step
    split at step <;> try contradiction
    rename_i path
    have bound := (h.reaches sent stable best path).1
    have reach := path.step ((h.targets sent stable best step bound).mpr ⟨_,edge⟩)
    obtain ⟨hi,_,found,ok⟩ := best.1.next _ _ step _ _ edge
    exact ⟨hi,_,by simp [filtered,reach,found],ok⟩
  intro active
  obtain ⟨_,here⟩ := Option.isSome_iff_exists.mp active
  obtain ⟨_,hit,_⟩ := best.2 filtered valid pc inside _ here
  unfold filtered at hit
  split at hit <;> first | assumption | contradiction

theorem Links.required_iff (h : Links p q c) (sent : Issued q c t) (stable : StablePolicy q.code (supported p q plan))
    (exists_ : ∃ a, Flow.Solution (env p q.decl plan) q.code a) (inside : pc < q.code.size) :
    RequiredSite (env p q.decl plan) q.code pc ↔ (t pc).isSome := by
  obtain ⟨table,infer,bound⟩ := Flow.solution_iff.mpr exists_
  have best := Flow.principal infer bound
  rw [required_site_iff best inside,h.active_iff sent stable (Vacancies.principal_facts best) inside]
  simp [Vacancies.project]

end ViveProofs.Typing.Producer
