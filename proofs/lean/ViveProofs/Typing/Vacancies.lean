-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Principal
import ViveProofs.Typing.Calls
import Vive.Core.Typing.Visits

/-! Admission infers sparse vacancies before visiting the slots. The
    declarative checker solves both at once. We relate their solutions
    by projecting a context onto its vacancy fact at each instruction. -/

namespace ViveProofs.Typing.Vacancies

open Vive.Core Vive.Core.Typing Vive.Analysis
open VacantSuffix (Fact put? effect_possible)

def transfer (g : Env) := VacantSuffix.outcomes g.plan (g.caller.mayRefuse g.withoutErr)
abbrev Solution (g : Env) := Flat.Solution (transfer g)
abbrev PrincipalFacts (g : Env) := Flat.Principal (transfer g)
private abbrev successors (g : Env) := Flat.edges (transfer g)

private theorem can_refuse :
    refuses g pc s op ↔ g.caller.mayRefuse g.withoutErr pc op ∧ (VacantSuffix.effect s.vacancy false op g.plan).isSome := by
  rw [effect_possible, refuses, Bool.and_eq_true]

private theorem from_fact (edge : (k,t) ∈ successors g code pc s.vacancy) :
    ∃ ins, code[pc]? = some ins ∧ ∃ u, Next g pc s ins k u ∧ u.vacancy = t := by
  unfold successors Flat.edges at edge
  split at edge <;> try contradiction
  rename_i ins fetch
  unfold transfer VacantSuffix.outcomes at edge
  split at edge
  · rename_i dst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp edge)
    exact ⟨_, fetch, s, .jump, rfl⟩
  · rename_i op y n
    rcases List.mem_cons.mp edge with hit | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hit
      exact ⟨_, fetch, _, .success, rfl⟩
    split at rest <;> try contradiction
    rename_i allowed
    obtain ⟨_, atFact, eq⟩ := List.mem_map.mp rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have taken := Option.mem_def.mp (Option.mem_toList.mp atFact)
    exact ⟨_, fetch, _, .refusal (can_refuse.mpr ⟨allowed, by rw [taken]; rfl⟩), by simp [advance, taken]⟩
  · contradiction

theorem PrincipalFacts.visited (best : PrincipalFacts g code a) (hi : pc < code.size) (at_ : a pc = some f) :
    ProcFlow.Visited code pc := by
  classical
  let clip := fun n => if ProcFlow.Visited code n then a n else none
  have only_ : Solution g code clip := by
    constructor
    · simpa only [Flat.Accepts,clip,ProcFlow.Visited.entry,if_true] using best.1.entry
    intro i v hit k t edge
    unfold clip at hit
    split at hit <;> try contradiction
    rename_i visit
    obtain ⟨ins,fetch,_,next,_⟩ := from_fact (s:=⟨#[],v⟩) edge
    have seen := visit.edge fetch next.member
    simpa only [Flat.Accepts,clip,seen,if_true] using best.1.next _ _ hit _ _ edge
  obtain ⟨_,hit,_⟩ := best.2 _ only_ _ hi _ at_
  unfold clip at hit
  split at hit <;> first | assumption | contradiction

def project (a : Flow.AtPC) (pc : Nat) := (a pc).map Point.vacancy

theorem project_solution (a : Flow.Solution g code atPC) : Solution g code (project atPC) := by
  constructor
  · intro nonempty
    obtain ⟨s, hit, fit⟩ := a.entry nonempty
    exact ⟨s.vacancy, by simp [project, hit], fit.2⟩
  rintro pc f hit k t edge
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨ins, fetch, out, next, rfl⟩ := from_fact edge
  obtain ⟨bound, target, stored, fits⟩ := a.next pc s ins hs fetch k out next
  exact ⟨bound, target.vacancy, by simp [project, stored], fits.2⟩

theorem to_fact (fetch : code[pc]? = some ins) (edge : Next g pc s ins k t)
    (fit : Flat.Fits s.vacancy f) :
    ∃ out, (k,out) ∈ successors g code pc f ∧ Flat.Fits t.vacancy out := by
  have lifted : ∃ out, (k,out) ∈ transfer g pc s.vacancy ins ∧ Flat.Fits t.vacancy out := by
    cases edge with
    | jump | success => exact ⟨_, List.mem_cons_self, .inr rfl⟩
    | refusal can =>
      obtain ⟨allowed, possible⟩ := can_refuse.mp can
      obtain ⟨out, hit⟩ := Option.isSome_iff_exists.mp possible
      exact ⟨out, by simp [transfer, VacantSuffix.outcomes, allowed, hit],
        .inr (by simp [advance, hit])⟩
    | @preflight ws n ts args yes no windows =>
      have allowed : g.caller.mayRefuse g.withoutErr pc (.call n ts args ws) := by
        cases ws <;> first | contradiction | rfl
      refine ⟨VacantSuffix.retain s.vacancy g.plan false (.call n ts args ws),
        by simp [transfer, VacantSuffix.outcomes, allowed, VacantSuffix.effect], ?_⟩
      cases s.vacancy <;> simp [Flat.Fits, VacantSuffix.retain, Option.filter]
  obtain ⟨_, move, less⟩ := lifted
  obtain ⟨v, next, covered⟩ := VacantSuffix.outcomes_monotone _ _ _ _ _ move _ fit
  exact ⟨v, by simpa [successors, Flat.edges, fetch, transfer] using next, less.trans covered⟩

/-- Intersect an assignment of frames with an independent assignment of
    vacancy facts. Incompatible facts exclude the site from the intersection. -/
private def meet (x : Option Point) (y : Option (Option Fact)) : Option Point := do
  let s ← x
  let f ← y
  if s.vacancy = none then some {s with vacancy := f}
  else if f = none ∨ f = s.vacancy then some s else none

private theorem meet_info (hit : meet x y = some s) :
    ∃ t f, x = some t ∧ y = some f ∧ s.frame = t.frame ∧
      Flat.Fits s.vacancy t.vacancy ∧ Flat.Fits s.vacancy f := by
  cases x <;> cases y <;> try contradiction
  rename_i t f
  refine ⟨t, f, rfl, rfl, ?_⟩
  simp only [meet, bind, Option.bind] at hit
  split at hit
  · cases hit
    exact ⟨rfl, .inl (by assumption), .inr rfl⟩
  · split at hit <;> try contradiction
    cases hit
    exact ⟨rfl, .inr rfl, by assumption⟩

private theorem meet_accepts (left : Found x (Weaker g s)) (right : Found y (Flat.Fits s.vacancy)) :
    Found (meet x y) (Weaker g s) := by
  obtain ⟨t, rfl, frames, facts⟩ := left
  obtain ⟨f, rfl, other⟩ := right
  simp only [meet, bind, Option.bind]
  split
  · exact ⟨_, rfl, frames, other⟩
  · rename_i held
    have same := facts.resolve_left held
    split
    · exact ⟨_, rfl, frames, facts⟩
    · simp_all [Flat.Fits]

private theorem meet_solution (left : Flow.Solution g code a) (right : Solution g code b) :
    Flow.Solution g code (fun pc => meet (a pc) (b pc)) := by
  constructor
  · intro pc bound s hit
    obtain ⟨t, _, here, _, eq, _⟩ := meet_info (Option.mem_toList.mp hit)
    simpa [Flow.Scoped, eq] using left.scope pc bound t (by simp [here])
  · intro nonempty
    exact meet_accepts (left.entry nonempty) (right.entry nonempty)
  intro pc s ins hit fetch k u edge
  obtain ⟨t, f, here, there, eq, x, y⟩ := meet_info hit
  have width := (left.scope pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fetch).1) t (by simp [here])).1
  have fit : Weaker g s t := ⟨⟨(congrArg Array.size eq).trans width, width, fun _ _ => .inl (by rw [eq])⟩, x⟩
  obtain ⟨out, step, weak⟩ := edge.weaker fit
  obtain ⟨bound, dst, dest, frame⟩ := left.next _ _ _ here fetch _ _ step
  obtain ⟨z, move, less⟩ := to_fact fetch edge y
  obtain ⟨_, fact, atK, final⟩ := right.next _ _ there _ _ move
  exact ⟨bound, meet_accepts ⟨dst, dest, weak.trans frame⟩ ⟨fact, atK, less.trans final⟩⟩

/-- The most precise joint assignment projects to the most precise
    assignment for vacancy propagation alone. -/
theorem principal_facts (best : PrincipalAssignment g code a) :
    PrincipalFacts g code (project a) := by
  refine ⟨project_solution best.1, ?_⟩
  intro b solved pc bound f atPC
  obtain ⟨s, here, rfl⟩ := Option.map_eq_some'.mp atPC
  obtain ⟨t, hit, weak⟩ := best.2 _ (meet_solution best.1 solved) pc bound s here
  obtain ⟨_, _, _, fact, _, _, target⟩ := meet_info hit
  exact ⟨_, fact, Flat.Fits.trans weak.2 target⟩

/-- On a nonempty body the executable sparse analysis and the principal
    typing agree at every instruction, including unreached instructions.
    This concerns the graph and the same named call policy in both passes. -/
theorem solve_project (best : PrincipalAssignment g code a) (nonempty : 0 < code.size) :
    ∃ t, VacantSuffix.solve code g.plan (g.caller.mayRefuse g.withoutErr) = some t ∧
      ∀ pc < code.size, Flat.lookup t pc = project a pc := by
  have pr := principal_facts best
  obtain ⟨t, run, _⟩ := Flat.solve_finer VacantSuffix.outcomes_monotone pr.1 nonempty
  exact ⟨t, run, fun _ hi => (Flat.principal VacantSuffix.outcomes_monotone run).unique pr hi⟩

private theorem keeps_empty (h : VacantSuffix.seeds (.step op y n) = false) :
    VacantSuffix.effect none ok op plan = some none := by
  unfold VacantSuffix.effect
  split
  · contradiction
  · rfl
  · rfl

private theorem no_seed (noneStart : code.any VacantSuffix.seeds = false)
    (edge : (k,t) ∈ successors g code pc none) : t = none := by
  unfold successors Flat.edges at edge
  split at edge <;> try contradiction
  rename_i ins fetch
  have h := Array.any_eq_false.mp noneStart pc (Array.getElem?_eq_some_iff.mp fetch).1
  rw [(Array.getElem?_eq_some_iff.mp fetch).2] at h
  cases ins <;> simp [transfer, VacantSuffix.outcomes] at edge
  case jump => exact edge.2
  case step =>
    simp [keeps_empty (Bool.eq_false_iff.mpr h)] at edge
    exact edge.elim (fun a => a.2) (fun a => a.2.1.symm)

/-- The admission pass skips procedures without a literal initialization.
    This shortcut preserves its answer at every declared site. -/
theorem suppressed_fact (best : PrincipalFacts g code a) (bound : pc < code.size) (hit : a pc = some f) :
    (VacantSuffix.analyze code g.plan (g.caller.mayRefuse g.withoutErr)).any (·.provesPut pc op) =
      (put? f op).isSome := by
  by_cases seeded : code.any VacantSuffix.seeds
  · simp only [VacantSuffix.analyze, seeded, if_true, pure_bind]
    obtain ⟨rows, run, _⟩ := Flat.solve_finer VacantSuffix.outcomes_monotone best.1 (by omega)
    have equal := (Flat.principal VacantSuffix.outcomes_monotone run).unique best bound
    change VacantSuffix.solve code _ _ = _ at run
    split <;> rename_i computed
    · cases Option.some.inj (run.symm.trans computed)
      have atPC := equal.trans hit
      change (put? (Flat.lookup rows pc).join op).isSome = _
      rw [atPC]; rfl
    · rw [run] at computed; contradiction
  · simp only [VacantSuffix.analyze, if_neg seeded]
    have empty := best.unseeded (fun _ _ _ e => no_seed (Bool.eq_false_iff.mpr seeded) e) bound hit
    rw [empty]; rfl

theorem suppressed_put (best : PrincipalAssignment g code a) (bound : pc < code.size) (hit : a pc = some s) :
    (VacantSuffix.analyze code g.plan (g.caller.mayRefuse g.withoutErr)).any (·.provesPut pc op) =
      (put? s.vacancy op).isSome :=
  suppressed_fact (principal_facts best) bound (by simp [project,hit])

/-- The predicate used in the production slot walk returns exactly the
    refusal bit of the joint declarative solution, on the same graph and
    with the same parameterized preservation and call-exit policies. -/
theorem production_refusal (best : PrincipalAssignment g code a) (bound : pc < code.size) (hit : a pc = some s) :
    VacantSuffix.possible (VacantSuffix.analyze code g.plan (g.caller.mayRefuse g.withoutErr)) pc op =
      refuses g pc s op := by
  rw [VacantSuffix.possible, suppressed_put best bound hit, refuses]
  cases put? s.vacancy op <;> rfl

/-- The coverage reader replays slot admission with the graph's indexed
    call policy. A typing and distinct binding groups identify that policy
    with the one used by the declarative rule at every active instruction. -/
theorem replayed_refusal (typed : Implicit p root plan n) (bindings : (p.methods.map Prod.fst).Nodup)
    (mem : q ∈ p.procs) (impl : body q) (bound : pc < q.code.size) (hit : n.point q.decl.name pc = some s) :
    VacantSuffix.possible (VacantSuffix.analyze q.code plan (q.decl.mayRefuse p.withoutErr.contains)) pc op =
      refuses (env p q.decl plan) pc s op := by
  rw [withoutErr_eq (d := q.decl) (plan := plan) typed.typed.procedures bindings]
  exact production_refusal (principal_assignment typed mem impl) bound hit

end ViveProofs.Typing.Vacancies
