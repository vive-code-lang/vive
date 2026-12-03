-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Observations

/-! Equality of the relevant facts suffices for the source and
    allocated vacancy analyses to suppress exactly the same edges. -/
namespace ViveProofs.Typing.Producer.Observations
open Vive.Core Vive.Analysis
open VacantSuffix (Fact put? effect)

private theorem samePut {pc : Nat} (r : ReadMap) (target : after[pc]? = some (.step (r.operation op) y n))
    (eq : focus after pc a = focus after pc b) : put? a op = put? b (r.operation op) := by
  rw [←put_eq r op,←put_focus (f:=a) target,eq,put_focus target]

theorem Keeps.effect_eq (r : ReadMap) (h : Keeps after pc p q op (r.operation op)) (go : Next after pc k)
    (eq : focus after pc a = focus after pc b) (put : put? a op = put? b (r.operation op)) :
    (effect a side op p).map (focus after k) = (effect b side (r.operation op) q).map (focus after k) := by
  have keep := h.retained (ok:=side) go eq
  cases op <;> try exact congrArg some keep
  case destination o | object o | host o | protocol o | bank o | sinit _ o =>
    cases o <;> first | rfl | exact congrArg some keep
  case sput i key value =>
    let op := Op.sput i key value
    let choose (u kept : Option Fact) := match u with
      | some v => if side then some (some v) else none
      | none => some kept
    change put? a op = put? b (r.operation op) at put
    change (choose (put? a op) _).map _ = (choose (put? b (r.operation op)) _).map _
    rw [put]
    cases put? b (r.operation op) <;> first | rfl | exact congrArg some keep

def Aligned (src dst : Vive.Core.Typing.Env) (before after : Array Instr) :=
  ∀ (r : ReadMap) pc op y n, before[pc]? = some (.step op y n) → after[pc]? = some (.step (r.operation op) y n) →
    Basic src dst pc op (r.operation op) ∧ Keeps after pc src.plan dst.plan op (r.operation op)

private theorem joined {a b : Option (Option Fact)} (mask : a.map (focus code pc) = b.map (focus code pc)) :
    focus code pc a.join = focus code pc b.join := by
  cases a <;> cases b <;> first | rfl | contradiction | exact Option.some.inj mask

private theorem sent {a b : Option (Option Fact)} (mask : a.map (focus code pc) = b.map (focus code pc)) :
    (a.toList.map (pc,·)).map (view code).point = (b.toList.map (pc,·)).map (view code).point := by
  cases a <;> cases b <;> first | rfl | contradiction | exact congrArg (fun f => [(pc,f)]) (Option.some.inj mask)

theorem Aligned.corresponds (h : Aligned src dst before after) (graph : Allocation.Allocates before after) :
    (view after).Corresponds (Vacancies.transfer src) before (Vacancies.transfer dst) after := by
  refine ⟨graph.size.symm,?_⟩
  intro pc a b eq
  obtain ⟨r,target⟩ := graph pc
  cases at_ : before[pc]? <;> simp only [at_,Option.map_none,Option.map_some] at target
  · simp [Flat.edges,at_,target]
  rename_i ins
  simp only [Flat.edges,at_,target]
  cases ins <;> try rfl
  case jump k =>
    have go : Next after pc k := ⟨[k],by simp [children,target,ReadMap.instruction],List.mem_cons_self⟩
    exact congrArg (fun f => [(k,f)]) (focus_next go eq)
  rename_i op y n
  change after[pc]? = some (.step (r.operation op) y n) at target
  obtain ⟨basic,keep⟩ := h _ _ _ _ _ at_ target
  have both : children after pc = .ok [y,n] := by simp [children,target]
  have put := samePut r target eq
  have yes := joined (keep.effect_eq (side:=true) r ⟨_,both,List.mem_cons_self⟩ eq put)
  have no := sent (keep.effect_eq (side:=false) r ⟨_,both,List.mem_cons_of_mem _ List.mem_cons_self⟩ eq put)
  simp only [ReadMap.instruction,Vacancies.transfer,VacantSuffix.outcomes,List.map_cons,basic]
  simp only [Flat.Projection.point,view,yes]
  congr 1
  rw [basic]
  cases dst.caller.mayRefuse dst.withoutErr pc (r.operation op) <;> first | rfl | exact no

theorem Aligned.feasible (h : Aligned src dst before after) (graph : Allocation.Allocates before after)
    (best : Vacancies.PrincipalFacts dst after a) (hit : a pc = some f) (r : ReadMap)
    (source : before[pc]? = some (.step op y n)) (target : after[pc]? = some (.step (r.operation op) y n)) :
    VacantSuffix.possible (VacantSuffix.analyze before src.plan (src.caller.mayRefuse src.withoutErr)) pc op =
      Producer.feasible dst pc f (r.operation op) := by
  have inside := (Array.getElem?_eq_some_iff.mp source).1
  have aligned := h.corresponds graph
  obtain ⟨_,first,_⟩ := Flat.solve_finer VacantSuffix.outcomes_monotone (aligned.symm.solution best.1) (by omega)
  have old := Flat.principal VacantSuffix.outcomes_monotone first
  obtain ⟨v,got,focus_⟩ := aligned.matching old best (by rwa [graph.size]) hit
  have fact := Vacancies.suppressed_fact (op:=op) old inside got
  have basic := (h r _ _ _ _ source target).1
  unfold VacantSuffix.possible Producer.feasible
  rw [fact,samePut r target focus_,basic]
  cases put? f (r.operation op) <;> rfl

private def affected (op : Op) (i : Nat) := match op with
  | .call _ _ args _ => args.contains i
  | _ => true

private theorem call_keeps (absent : args.contains i = false) : CallFrame.keeps plan i ok (.call name ts args ws) := by
  apply List.all_eq_true.mpr
  rintro ⟨a,j⟩ mem
  have ne : a ≠ i := fun eq => by simp [←eq,List.fst_mem_of_mem_zipIdx mem] at absent
  simp [ne]

def transparent (code : Array Instr) (pc : Nat) : Instr → Bool
  | .step op .. => stable op || clear code pc (affected op)
  | _ => true

theorem transparent_keeps (r : ReadMap) (ok : transparent code pc (.step (r.operation op) y n)) :
    Keeps code pc p q op (r.operation op) := by
  intro i relevant side
  rcases Bool.or_eq_true_iff.mp ok with old | new_
  · exact keeps_eq _ _ (by rwa [←stable_eq r op])
  have absent := released new_ relevant
  cases op <;> try contradiction
  case call =>
    rw [Allocation.map_call] at absent ⊢
    exact (call_keeps absent).trans (call_keeps absent).symm
  case destination o | object o | host o | protocol o | bank o => cases o <;> contradiction

end ViveProofs.Typing.Producer.Observations

namespace ViveProofs.Typing.Producer
open Vive.Core

def StablePolicy (code : Array Instr) := UsesFacts code → ∀ pc ∈ List.range code.size, Observations.transparent code pc code[pc]!

theorem StablePolicy.legacy (old : UsesFacts code → Every code stable) : StablePolicy code := by
  intro need pc bound
  have hi := List.mem_range.mp bound
  rw [getElem!_pos code pc hi]
  cases eq : code[pc] <;> try rfl
  exact Bool.or_eq_true_iff.mpr (.inl (old need _ _ _ _ (Array.getElem?_eq_some_iff.mpr ⟨hi,eq⟩)))

theorem StablePolicy.aligned (h : StablePolicy code) (need : UsesFacts code) :
    Observations.Aligned (Vive.Core.Typing.env p d a) (Vive.Core.Typing.env p d b) raw code := by
  intro r pc op y n _ hit
  refine ⟨(Allocation.mayRefuse_eq _ _ _).symm,Observations.transparent_keeps (y:=y) (n:=n) r ?_⟩
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  simpa only [getElem!_pos code pc hi,eq] using h need pc (List.mem_range.mpr hi)

theorem StablePolicy.feasible (h : StablePolicy code) (graph : Allocation.Allocates raw code)
    (best : Vacancies.PrincipalFacts (Vive.Core.Typing.env p d plan) code a) (hit : a pc = some f) (r : ReadMap)
    (source : raw[pc]? = some (.step op y n)) (target : code[pc]? = some (.step (r.operation op) y n)) :
    let src := Vive.Core.Typing.env p d pre
    VacantSuffix.possible (VacantSuffix.analyze raw pre (d.mayRefuse src.withoutErr)) pc op =
      Producer.feasible (Vive.Core.Typing.env p d plan) pc f (r.operation op) := by
  classical
  by_cases need : UsesFacts code
  · exact (h.aligned (a:=pre) need).feasible graph best hit r source target
  have local_ : Compatible (Vive.Core.Typing.env p d pre) (Vive.Core.Typing.env p d plan) raw code :=
    fun _ _ _ _ _ _ _ => ⟨(Allocation.mayRefuse_eq _ _ _).symm, fun h => (need h).elim⟩
  exact local_.feasible graph best hit r source target

end ViveProofs.Typing.Producer
