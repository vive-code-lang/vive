-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Seeded
import ViveProofs.Typing.Producer.Visited

/-! The vacancy analysis makes identical decisions before and after
    allocation. The caller consults a plan only for forwarded slots
    whose own initialization established the suffix fact. -/
namespace ViveProofs.Typing.Producer.Tables
open Vive.Core Vive.Core.Typing Vive.Analysis
open VacantSuffix (Fact)

theorem forwarded {pc : Nat} (yes : Tracked code i) (site : code[pc]? = some (.step (.call name ts args ws) y n))
    (actual : (i,j) ∈ args.zipIdx) : (name,j) ∈ CallFrame.demands code := by
  have present := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨i,yes⟩
  simp only [CallFrame.demands,present,Bool.false_eq_true,↓reduceIte]
  exact CallFrame.forwards_iff.mpr ⟨_,_,_,_,_,i,Array.mem_toList_iff.mpr (Array.mem_of_getElem? site),actual,
    Std.HashSet.mem_iff_contains.mp yes⟩

def comparison (tables : Std.HashSet Nat) (a b : CallFrame.Plan) : Op → Bool
  | .call name _ args _ => args.zipIdx.all fun (i,j) => !tables.contains i ||
      ((a.contains (name,j,true) == b.contains (name,j,true)) && (a.contains (name,j,false) == b.contains (name,j,false)))
  | _ => true

def Matching (code : Array Instr) (a b : CallFrame.Plan) := EveryVisited code (comparison (CallFrame.tracked code) a b)

instance : Decidable (Matching code a b) := by unfold Matching; infer_instance

theorem Matching.get (match_ : Matching code a b) (active : ProcFlow.Visited code pc)
    (site : code[pc]? = some (.step (.call name ts args ws) y n)) (yes : Tracked code i) (arg : (i,j) ∈ args.zipIdx) :
    a.contains (name,j,side) = b.contains (name,j,side) := by
  have test := List.all_eq_true.mp (match_ _ _ _ _ active site) (i,j) arg
  simp only [Std.HashSet.mem_iff_contains.mp yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at test
  cases side <;> first | exact test.1 | exact test.2

theorem matching (agree : ∀ {pc name ts args ws y n i j side}, ProcFlow.Visited code pc →
    code[pc]? = some (.step (.call name ts args ws) y n) → Tracked code i → (i,j) ∈ args.zipIdx →
    (a : CallFrame.Plan).contains (name,j,side) = (b : CallFrame.Plan).contains (name,j,side)) : Matching code a b := by
  intro pc op y n seen site
  unfold comparison
  split <;> try rfl
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ mem
  by_cases used : Tracked code i
  · simp [agree seen site used mem]
  have nil : (CallFrame.tracked code).contains i = false := Bool.eq_false_iff.mpr (fun h => used (Std.HashSet.mem_iff_contains.mpr h))
  simp [nil]

theorem Matching.refl (code plan) : Matching code plan plan := matching (fun _ _ _ _ => rfl)

theorem Matching.trans (l : Matching code a b) (r : Matching code b c) : Matching code a c :=
  matching (fun active site used mem => (l.get active site used mem).trans (r.get active site used mem))

theorem Agrees.matching (all : Agrees code a b) : Matching code a b :=
  Tables.matching (fun _ site used mem => all _ (forwarded used site mem))

private theorem Matching.call {pc : Nat} (claims : Matching code a b) (yes : Tracked code i) (active : ProcFlow.Visited code pc)
    (site : code[pc]? = some (.step (.call name ts args ws) y n)) :
    CallFrame.keeps a i side (.call name ts args ws) = CallFrame.keeps b i side (.call name ts args ws) := by
  have eq (x j : Nat) (mem : (x,j) ∈ args.zipIdx) :
      (x != i || (a.contains (name,j,side) && !ws.any (·.position == j))) =
      (x != i || (b.contains (name,j,side) && !ws.any (·.position == j))) := by
    by_cases here : x = i
    · subst x
      rw [claims.get active site yes mem]
    simp [bne_iff_ne.mpr here]
  apply Bool.eq_iff_iff.mpr
  simp only [CallFrame.keeps,List.all_eq_true]
  constructor <;> rintro ok ⟨slot,index⟩ pair <;> have has := ok (slot,index) pair
  · simpa only [eq _ _ pair] using has
  simpa only [eq _ _ pair] using has

private theorem Matching.kept {pc : Nat} {r : ReadMap} (claims : Matching code a b) (yes : Tracked code i) (active : ProcFlow.Visited code pc)
    (site : code[pc]? = some (.step (r.operation op) y n)) (types : ResolvedCode g code) (map : r.Typed g.slots) :
    CallFrame.keeps a i side op = CallFrame.keeps b i side (r.operation op) := by
  have c := tracked_type types yes
  by_cases prim : primitive op
  · exact primitive_keeps c map (types site) prim
  rw [keeps c map (types site)]
  unfold primitive at prim
  split at prim <;> try contradiction
  rw [ReadMap.call] at site ⊢
  exact claims.call yes active site

private theorem effect {r : ReadMap} (keep : ∀ f', f = some f' →
    CallFrame.keeps a f'.table side op = CallFrame.keeps b f'.table side (r.operation op)) :
    VacantSuffix.effect f side op a = VacantSuffix.effect f side (r.operation op) b := by
  have retained : VacantSuffix.retain f a side op = VacantSuffix.retain f b side (r.operation op) := by
    cases f <;> try rfl
    rename_i f
    unfold VacantSuffix.retain Option.filter
    simp only [keep f rfl]
  exact effect_of_retain r retained

theorem Matching.same (sent : Issued q c t) (typed : ResolvedCode (env p q.decl b) q.code) (claims : Matching q.code a b) :
    SameFlow (env p q.decl a) (env p q.decl b) c.code q.code := by
  refine ⟨sent.graph.size.symm,sent.graph.tracked,fun _ => visits sent.graph,?_⟩
  intro pc f seen has
  simp only [Seeded,Tracked,sent.graph.tracked] at has
  obtain ⟨r,ty,target⟩ := sent.physical pc
  cases input : c.code[pc]? <;> simp only [input,Option.map_none,Option.map_some] at target
  · simp [Flat.edges,input,target]
  rename_i ins
  cases ins <;> simp only [Flat.edges,input,target,Option.map,ReadMap.instruction,Vacancies.transfer,VacantSuffix.outcomes]
  rename_i op y n
  have produce (side : Bool) : VacantSuffix.effect f side op a = VacantSuffix.effect f side (r.operation op) b :=
    effect (fun v hit => claims.kept (has v hit) ((visits sent.graph).mp seen) target typed ty)
  rw [Allocation.mayRefuse_eq]
  simp only [env,produce]

theorem Matching.feasible {r : ReadMap} (sent : Issued q c t) (typed : ResolvedCode (env p q.decl plan) q.code)
    (claims : Sparse q.decl → Matching q.code pre plan)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code points) (at_ : points pc = some f)
    (input : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n)) :
    let src := env p q.decl pre
    VacantSuffix.possible (VacantSuffix.analyze c.code pre (q.decl.mayRefuse src.withoutErr)) pc op =
      Producer.feasible (env p q.decl plan) pc f (r.operation op) := by
  classical
  by_cases enabled : UsesFacts q.code
  · have sparse := sparse_of_seeds typed enabled.1
    have same := (claims sparse).same sent typed
    have pr := same.symm.principal best
    have valid := Vacancies.suppressed_fact (op:=op) pr (Array.getElem?_eq_some_iff.mp input).1 at_
    change (_ && !(suppress (env p q.decl pre) c.code pc op)) = _
    rw [suppress,valid]
    simp only [Producer.feasible,Allocation.mayRefuse_eq,put_eq]
    cases VacantSuffix.put? f op <;> rfl
  have local_ : Compatible (env p q.decl pre) (env p q.decl plan) c.code q.code :=
    fun _ _ _ _ _ _ _ => ⟨(Allocation.mayRefuse_eq _ _ _).symm, fun h => (enabled h).elim⟩
  exact local_.feasible sent.graph best at_ r input target

end ViveProofs.Typing.Producer.Tables
