-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Entry
import ViveProofs.Typing.Vacancies

/-! Transport sparse vacancy inference through allocation. Each read map
    preserves the table and literal index of a put. Only a body with a
    literal initialization and a literal put needs matching preservation
    summaries to compare its refusal predicates. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing Vive.Analysis
open VacantSuffix (put?)

def primitive : Op → Bool
  | .call .. => false
  | _ => true

theorem primitive_eq (r : ReadMap) (op : Op) : primitive (r.operation op) = primitive op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

theorem mayRefuse_eq {d d' : Proc} (op : Op) (prim : primitive op) :
    d.mayRefuse quiet pc op = d'.mayRefuse other pc op := by
  simp only [Proc.mayRefuse]
  split <;> first | contradiction | rfl

theorem put_eq (r : ReadMap) (op : Op) : put? f (r.operation op) = put? f op := by
  cases f <;> try rfl
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl
  case sput _ i _ => cases i <;> rfl

/-- The sparse transfer preserves the same table for both physical
    and renamed read operands on these primitives. -/
def stable : Op → Bool
  | .call .. | .boolEq .. | .returnOctets _ _ false | .object (.restore _ _ _ _ false) | .relateRefs .. | .exchangeField .. | .hashRef .. => false
  | _ => true

theorem stable_eq (r : ReadMap) (op : Op) : stable (r.operation op) = stable op := by
  cases op <;> try rfl
  case destination o | host o | protocol o | bank o | returnOctets _ _ o => cases o <;> rfl
  case object o =>
    cases o <;> try rfl
    rename_i edit
    cases edit <;> rfl

theorem keeps_eq (r : ReadMap) (op : Op) (prim : stable op) :
    CallFrame.keeps src i ok op = CallFrame.keeps dst i ok (r.operation op) := by
  cases op <;> try rfl
  all_goals try contradiction
  case destination o | host o | protocol o | bank o => cases o <;> rfl
  case object o =>
    cases o <;> try rfl
    rename_i edit
    cases edit <;> first | contradiction | rfl
  case returnOctets _ _ edit => cases edit <;> first | contradiction | rfl
  case' caseOf _ _ _ edit => cases edit
  all_goals simp [ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,CallFrame.keeps,Range.writtenSlots]

theorem seed_eq (r : ReadMap) (ins : Instr) : VacantSuffix.seeds (r.instruction ins) = VacantSuffix.seeds ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o | sinit _ o => cases o <;> rfl

def literal : Op → Bool
  | .sput _ (.lit _) _ => true
  | _ => false

theorem no_literal (h : literal op = false) : put? f op = none := by
  cases f <;> try rfl
  unfold literal at h
  split at h <;> try contradiction
  unfold put?
  simp only [bind,Option.bind]

def UsesFacts (code : Array Instr) :=
  code.any VacantSuffix.seeds ∧ ∃ pc : Nat, ∃ op y n, code[pc]? = some (.step op y n) ∧ literal op

def Keeps (src dst : Env) (op op' : Op) :=
  ∀ i ok, CallFrame.keeps src.plan i ok op = CallFrame.keeps dst.plan i ok op'

def Basic (src dst : Env) (pc : Nat) (op op' : Op) :=
  src.caller.mayRefuse src.withoutErr pc op = dst.caller.mayRefuse dst.withoutErr pc op'

def Compatible (src dst : Env) (before after : Array Instr) :=
  ∀ (r : ReadMap) pc op y n, before[pc]? = some (.step op y n) → after[pc]? = some (.step (r.operation op) y n) →
    Basic src dst pc op (r.operation op) ∧ (UsesFacts after → Keeps src dst op (r.operation op))

def Every (code : Array Instr) (p : Op → Bool) := ∀ (pc : Nat) op y n, code[pc]? = some (.step op y n) → p op

def LocalPolicy (code : Array Instr) := Every code primitive ∧ (UsesFacts code → Every code stable)

theorem LocalPolicy.compatible (h : LocalPolicy after) (_body : src.caller.body = dst.caller.body) :
    Compatible src dst before after := by
  intro r pc op y n _ target
  have prim := h.1 _ _ _ _ target
  rw [primitive_eq] at prim
  refine ⟨(mayRefuse_eq _ prim).trans (Allocation.mayRefuse_eq _ r _).symm,?_⟩
  intro seeded i ok
  have avail := h.2 seeded _ _ _ _ target
  rw [stable_eq] at avail
  exact keeps_eq _ _ avail

theorem Keeps.retain (h : Keeps src dst op op') :
    VacantSuffix.retain f src.plan ok op = VacantSuffix.retain f dst.plan ok op' := by
  unfold VacantSuffix.retain
  congr 1
  funext v
  exact h _ _

theorem effect_of_retain (r : ReadMap) (keep : VacantSuffix.retain f a ok op = VacantSuffix.retain f b ok (r.operation op)) :
    VacantSuffix.effect f ok op a = VacantSuffix.effect f ok (r.operation op) b := by
  cases op <;> try exact congrArg some keep
  case destination o | object o | host o | protocol o | bank o | sinit _ o =>
    cases o <;> first | rfl | exact congrArg some keep
  case sput table idx value =>
    let op := Op.sput table idx value
    let choose (p t : Option VacantSuffix.Fact) := match p with
      | some v => if ok then some (some v) else none
      | none => some t
    change choose (put? f op) _ = choose (put? f (r.operation op)) _
    rw [put_eq,keep]

theorem Keeps.effect (r : ReadMap) (h : Keeps src dst op (r.operation op)) :
    VacantSuffix.effect f ok op src.plan = VacantSuffix.effect f ok (r.operation op) dst.plan :=
  effect_of_retain r h.retain

theorem Compatible.edges (h : Compatible src dst before after) (graph : Allocation.Allocates before after)
    (seed : UsesFacts after) (pc : Nat) (f : Option VacantSuffix.Fact) :
    Flat.edges (Vacancies.transfer src) before pc f = Flat.edges (Vacancies.transfer dst) after pc f := by
  obtain ⟨r,eq⟩ := graph pc
  cases at_ : before[pc]? <;> simp only [at_,Option.map_none,Option.map_some] at eq
  · simp [Flat.edges,at_,eq]
  rename_i ins
  cases ins <;> simp only [Flat.edges,at_,eq,Option.map,ReadMap.instruction,Vacancies.transfer,VacantSuffix.outcomes]
  rename_i op y n
  obtain ⟨possible,keep⟩ := h _ _ _ _ _ at_ eq
  rw [possible,(keep seed).effect r,(keep seed).effect r]

theorem Compatible.facts (h : Compatible src dst before after) (graph : Allocation.Allocates before after)
    (seed : UsesFacts after) (best : Vacancies.PrincipalFacts dst after a) :
    Vacancies.PrincipalFacts src before a := by
  have eq (b) : Vacancies.Solution src before b ↔ Vacancies.Solution dst after b := by
    constructor
    · intro sol; constructor
      · rw [graph.size]; exact sol.entry
      intro pc f hit k v edge
      rw [←h.edges graph seed] at edge
      rw [graph.size]; exact sol.next _ _ hit _ _ edge
    intro sol; constructor
    · rw [←graph.size]; exact sol.entry
    intro pc f hit k v edge
    rw [h.edges graph seed] at edge
    rw [←graph.size]; exact sol.next _ _ hit _ _ edge
  refine ⟨(eq _).mpr best.1,fun b s => ?_⟩
  rw [←graph.size]
  exact best.2 _ ((eq _).mp s)

def suppress (g : Env) (code : Array Instr) (pc : Nat) (op : Op) :=
  (VacantSuffix.analyze code g.plan (g.caller.mayRefuse g.withoutErr)).any (·.provesPut pc op)

theorem Compatible.suppresses_fact (h : Compatible src dst before after) (graph : Allocation.Allocates before after)
    (best : Vacancies.PrincipalFacts dst after a) (hit : a pc = some f) (r : ReadMap)
    (target : after[pc]? = some (.step (r.operation op) y n)) :
    suppress src before pc op = suppress dst after pc (r.operation op) := by
  have bound := (Array.getElem?_eq_some_iff.mp target).1
  unfold suppress
  by_cases seeded : after.any VacantSuffix.seeds
  · by_cases lit : literal (r.operation op)
    · have use_ : UsesFacts after := ⟨seeded,pc,_,_,_,target,lit⟩
      have pr := h.facts graph use_ best
      rw [Vacancies.suppressed_fact pr (graph.size ▸ bound) hit,Vacancies.suppressed_fact best bound hit,put_eq]
    have noPut (f) : put? f (r.operation op) = none := no_literal (Bool.eq_false_iff.mpr lit)
    rw [Vacancies.suppressed_fact best bound hit,noPut]
    cases VacantSuffix.analyze before src.plan _ <;> simp [VacantSuffix.Certificate.provesPut,←put_eq r op,noPut]
  have no : ¬before.any VacantSuffix.seeds := by rwa [←graph.any_eq _ seed_eq]
  simp [VacantSuffix.analyze,seeded,no]

theorem Compatible.suppresses (h : Compatible src dst before after) (graph : Allocation.Allocates before after)
    (best : PrincipalAssignment dst after a) (hit : a pc = some s) (r : ReadMap)
    (target : after[pc]? = some (.step (r.operation op) y n)) :
    suppress src before pc op = suppress dst after pc (r.operation op) :=
  h.suppresses_fact graph (Vacancies.principal_facts best)
    (show Vacancies.project a pc = some s.vacancy by simp [Vacancies.project,hit]) r target

def feasible (g : Env) (pc : Nat) (f : Option VacantSuffix.Fact) (op : Op) :=
  g.caller.mayRefuse g.withoutErr pc op && (put? f op).isNone

theorem Compatible.feasible (h : Compatible src dst before after) (graph : Allocation.Allocates before after)
    (best : Vacancies.PrincipalFacts dst after a) (hit : a pc = some f) (r : ReadMap)
    (source : before[pc]? = some (.step op y n)) (target : after[pc]? = some (.step (r.operation op) y n)) :
    VacantSuffix.possible (VacantSuffix.analyze before src.plan (src.caller.mayRefuse src.withoutErr)) pc op =
      Producer.feasible dst pc f (r.operation op) := by
  have base := (h _ _ _ _ _ source target).1
  have skip := h.suppresses_fact graph best hit r target
  have bound := (Array.getElem?_eq_some_iff.mp target).1
  change (_ && !(suppress src before pc op)) = _
  rw [base,skip,suppress,Vacancies.suppressed_fact best bound hit]
  unfold Producer.feasible
  cases put? f (r.operation op) <;> rfl

theorem Compatible.possible (h : Compatible src dst before after) (graph : Allocation.Allocates before after)
    (best : PrincipalAssignment dst after a) (hit : a pc = some s) (r : ReadMap)
    (source : before[pc]? = some (.step op y n)) (target : after[pc]? = some (.step (r.operation op) y n)) :
    VacantSuffix.possible (VacantSuffix.analyze before src.plan (src.caller.mayRefuse src.withoutErr)) pc op =
      refuses dst pc s (r.operation op) := by
  exact h.feasible graph (Vacancies.principal_facts best) (show Vacancies.project a pc = some s.vacancy by simp [Vacancies.project,hit]) r source target

theorem Issued.branch (sent : Issued q c t) (local_ : LocalPolicy q.code)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) (hit : a pc = some s) (r : ReadMap)
    (source : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    c.possible pc op = refuses (env p q.decl plan) pc s (r.operation op) := by
  have header := sent.body
  have graph := sent.graph
  obtain ⟨program,d,code,quiet,pre,rfl⟩ := sent.recorded.trace.configured
  let raw := {env p d pre with withoutErr := quiet.contains}
  have h : Compatible raw (env p q.decl plan) code q.code := local_.compatible header
  exact h.possible graph best hit r source target

end ViveProofs.Typing.Producer
