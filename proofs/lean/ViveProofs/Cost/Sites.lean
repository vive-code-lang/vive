-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Propagation

/-! A bound for each instruction in the sparse worklist. The analysis
    can charge strict cell changes to any decreasing rank. This lets
    a client exploit its own type or control-flow information. -/
namespace ViveProofs.Cost.Propagation

open Vive.Analysis Vive.Analysis.Propagation
open Worklist (weight)

variable {α ι ε : Type} {g : Rules α ι ε} {code : Array ι}

/-- Pending indices in the order in which `issue` is called. -/
def visits (history : List (Work α)) := history.flatMap Work.changed

@[simp] theorem length_visits (history : List (Work α)) : (visits history).length = sites history := by
  simp [visits,sites,weight,List.length_flatMap]

/-- A strictly lower potential after any proper extension of a cell. -/
def Falls (d : Domain α) (rank : α → Nat) := ∀ {x y}, d.le x y → x ≠ y → rank y < rank x

private def left (rank : Option α → Nat) (table : Table α) (pc : Nat) := (table[pc]?.map rank).getD 0

private theorem paid (h : Revisions g a xs b) (decrease : Falls g.domain rank) (pc : Nat) :
    xs.count pc + left rank b pc ≤ left rank a pc := by
  induction h with
  | empty => simp
  | put _ i hi grow diff ih =>
    by_cases same : i = pc
    · subst i
      have lt := decrease grow diff
      simp [left,hi] at ih ⊢
      omega
    simpa [left,List.count_cons,same] using ih

variable [DecidableEq α]

private theorem site (run : Trace g code w history result) (decrease : Falls g.domain rank) (pc : Nat) :
    (visits history).count pc ≤ w.changed.count pc + left rank w.table pc := by
  induction run with
  | rejected | fixed => simp [visits]
  | next hit _ _ ih =>
    have charge := paid (completed hit).revisions decrease pc
    simp only [visits,List.flatMap_cons,List.count_append] at ih ⊢
    omega

/-- At most `rank none` queries per instruction. The initial request
    for zero is the only possible query outside the instruction array
    and occurs only for an empty array. -/
theorem Trace.count (run : Trace g code (first g code) history result)
    (decrease : Falls g.domain rank) (initial : g.domain.le none (some g.initial)) (pc : Nat) :
    (visits history).count pc ≤ if pc < code.size then rank none else if pc = 0 then 1 else 0 := by
  have lt := decrease initial (by simp)
  have bound := site run decrease pc
  simp only [first,left,start,Array.getElem?_setIfInBounds,Array.getElem?_replicate,List.count_cons,
    List.count_nil] at bound
  by_cases zero : pc = 0
  · subst pc
    by_cases ok : 0 < code.size <;> simp_all <;> omega
  by_cases ok : pc < code.size <;> simp_all [Ne.symm zero]

/-- A seed with no remaining precision never needs another visit. -/
theorem Trace.seed_once (run : Trace g code (first g code) history result)
    (decrease : Falls g.domain rank) (bottom : rank (some g.initial) = 0) :
    (visits history).count 0 = 1 := by
  have seen : 0 ∈ visits history := by cases run <;> simp [visits,first]
  have pos := List.count_pos_iff.mpr seen
  have bound := site run decrease 0
  by_cases empty : 0 < code.size <;>
    simp [first,left,start,empty,Array.getElem?_setIfInBounds,bottom] at bound <;> omega

/-- Sum a per-instruction cost over all actual visits. For an empty
    graph, a price based on instructions can assign zero to the seed. -/
theorem Trace.weighted (run : Trace g code (first g code) history result)
    (decrease : Falls g.domain rank) (initial : g.domain.le none (some g.initial))
    (price : Nat → Nat) (zero : code.size = 0 → price 0 = 0) :
    weight price (visits history) ≤ rank none * weight price (List.range code.size) := by
  apply Worklist.copies
  intro i hit nz
  have bound := run.count decrease initial i
  by_cases valid : i < code.size
  · exact ⟨List.mem_range.mpr valid,by simpa [valid] using bound⟩
  have exists_ := List.count_pos_iff.mpr hit
  by_cases same : i = 0
  · subst i; exact (nz (zero (by omega))).elim
  simp [valid,same] at bound
  omega

theorem Trace.total (run : Trace g code (first g code) history result)
    (decrease : Falls g.domain rank) (initial : g.domain.le none (some g.initial)) :
    sites history ≤ max 1 (code.size * rank none) := by
  by_cases empty : code.size = 0
  · have bound := run.sites_le
    simp only [first,List.length_singleton,potential_eq,potential,empty,if_true] at bound
    simpa [empty] using bound
  have cost := run.weighted decrease initial (fun _ => 1) (fun e => (empty e).elim)
  simp only [Worklist.weight_one,length_visits,List.length_range,Nat.mul_comm (rank none)] at cost
  omega

omit [DecidableEq α] in
private theorem generated_weight (bound : ∀ a pc, (issue g code a pc).length ≤ price pc)
    (history : List (Work α)) : generated g code history ≤ weight price (visits history) := by
  have one : ∀ w : Work α, (requests g code w).length ≤ weight price w.changed := by
    intro w
    unfold requests
    induction w.changed with
    | nil => simp
    | cons pc rest ih => simpa using Nat.add_le_add (bound w.table pc) ih
  induction history with
  | nil => simp [generated,visits]
  | cons w ws ih =>
    simpa [generated,visits,Worklist.weight_append] using Nat.add_le_add (one w) ih

/-- Static fanout can differ by instruction. Multiply its sum by
    the per-site visit bound to cover all generated demands. -/
theorem Trace.edges (run : Trace g code (first g code) history result)
    (decrease : Falls g.domain rank) (initial : g.domain.le none (some g.initial))
    (bound : ∀ a pc, (issue g code a pc).length ≤ price pc) (zero : code.size = 0 → price 0 = 0) :
    generated g code history ≤ rank none * weight price (List.range code.size) :=
  Nat.le_trans (generated_weight bound _) (run.weighted decrease initial price zero)

end ViveProofs.Cost.Propagation
