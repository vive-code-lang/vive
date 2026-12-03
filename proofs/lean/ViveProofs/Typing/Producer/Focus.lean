-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Observations
import ViveProofs.Typing.Producer.Promises

/-! Equality of the relevant facts suffices for the source and
    allocated vacancy analyses to suppress exactly the same edges. -/
namespace ViveProofs.Typing.Producer.Observations
open Vive.Core Vive.Analysis
open VacantSuffix (Fact put? effect)

private theorem samePut {pc : Nat} (r : ReadMap) (target : after[pc]? = some (.step (r.operation op) y n))
    (eq : focus after pc a = focus after pc b) : put? a op = put? b (r.operation op) := by
  rw [←put_eq r op,←put_focus (f:=a) target,eq,put_focus target]

theorem Keeps.effect_eq (r : ReadMap) (h : Keeps after k p q op (r.operation op) side) (go : Next after pc k)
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
    Basic src dst pc op (r.operation op) ∧ Keeps after y src.plan dst.plan op (r.operation op) true ∧
      Keeps after n src.plan dst.plan op (r.operation op) false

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
  have yes := joined (keep.1.effect_eq (side:=true) r ⟨_,both,List.mem_cons_self⟩ eq put)
  have no := sent (keep.2.effect_eq (side:=false) r ⟨_,both,List.mem_cons_of_mem _ List.mem_cons_self⟩ eq put)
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

end ViveProofs.Typing.Producer.Observations
