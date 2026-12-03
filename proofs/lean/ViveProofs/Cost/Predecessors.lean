-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import ViveProofs.Cost.Memoization

/-! The predecessor pass counts incoming edges with multiplicity and
    adds a synthetic predecessor at entry. It may retain extra sites
    to handle a delayed success queued across a refusal backedge. -/
namespace ViveProofs.Cost.Admission

open Vive.Core
open Worklist (weight)
open Memoization.Graph (seed)

/-- Static edges in visit order, before learning which refusals are
    infeasible in this program. -/
def targets (code : Array Instr) (pc : Nat) := code[pc]!.successors.reverse

def parents (code : Array Instr) (pc : Nat) :=
  weight (fun i => (targets code i).count pc) (List.range code.size)

private theorem ordered (code : Array Instr) :
    (List.range code.size).map (fun i => code[i]!) = code.toList := by
  apply List.ext_getElem
  · simp
  intro i h _
  simp only [List.length_map,List.length_range] at h
  simp [getElem!_pos code i h]

private theorem parents_eq (code : Array Instr) (pc : Nat) :
    parents code pc = weight (fun ins => ins.successors.count pc) code.toList := by
  conv => rhs; rw [← ordered code]
  simp [parents,targets,weight,List.count_reverse,List.map_map,Function.comp_def]

private abbrev bump (xs : Array Nat) (i : Nat) := xs.modify i (· + 1)

private theorem bump_eq (xs : Array Nat) (i pc : Nat) (hi : pc < xs.size) :
    (bump xs i)[pc]! = xs[pc]! + if i = pc then 1 else 0 := by
  have bound : pc < (bump xs i).size := by simpa using hi
  rw [getElem!_pos _ pc bound, getElem!_pos xs pc hi,Array.getElem_modify]
  split <;> simp_all

private theorem counts (xs : Array Nat) (targets : List Nat) (pc : Nat) (hi : pc < xs.size) :
    let out := targets.foldl bump xs
    out.size = xs.size ∧ out[pc]! = xs[pc]! + targets.count pc := by
  induction targets generalizing xs with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨size,cell⟩ := ih (bump xs i) (by simpa [bump] using hi)
    simp only [List.foldl_cons,List.count_cons,beq_iff_eq]
    rw [size,cell,bump_eq _ _ _ hi]
    simp [bump,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem grow_if (xs : Array Nat) (key : Nat) (when_ : Bool) (hi : pc < xs.size) :
    let out := if when_ then bump xs key else xs
    out.size = xs.size ∧ xs[pc]! ≤ out[pc]! := by
  cases when_
  · simp
  simp only [if_true]
  exact ⟨Array.size_modify,by rw [bump_eq _ _ _ hi]; omega⟩

private theorem count_targets (code : Array Instr) (ins : Instr)
    (xs : Array Nat) (pc : Nat) (hi : pc < xs.size) :
    let out := Check.Flow.countTargets code xs ins
    out.size = xs.size ∧ xs[pc]! + ins.successors.count pc ≤ out[pc]! := by
  have acc := counts xs ins.successors pc hi
  unfold Check.Flow.countTargets
  let ys := ins.successors.foldl bump xs
  have index : pc < ys.size := by rw [acc.1]; exact hi
  change (let out := match ins.successors with
    | [yes,no] => if code[no]? matches some (.jump _) | some (.step ..) then bump ys yes else ys
    | _ => ys
    out.size = xs.size ∧ xs[pc]! + ins.successors.count pc ≤ out[pc]!)
  split
  · rename_i y no eq
    have h := grow_if ys y (code[no]? matches some (.jump _) | some (.step ..)) index
    exact ⟨h.1.trans acc.1,acc.2 ▸ h.2⟩
  · exact ⟨acc.1,Nat.le_of_eq acc.2.symm⟩

private theorem fold (code : Array Instr) (xs : Array Nat) (ins : List Instr)
    (pc : Nat) (hi : pc < xs.size) :
    let out := ins.foldl (Check.Flow.countTargets code) xs
    out.size = xs.size ∧ xs[pc]! + weight (fun i => i.successors.count pc) ins ≤ out[pc]! := by
  induction ins generalizing xs with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨size,cell⟩ := count_targets code i xs pc hi
    obtain ⟨len,subtotal⟩ := ih (Check.Flow.countTargets code xs i) (by rw [size]; exact hi)
    simp only [List.foldl_cons, Worklist.weight_cons]
    exact ⟨len.trans size,by omega⟩

/-- Every instruction whose frame the production pass leaves transient
    has at most one incoming edge, counting the entry seed. -/
theorem predecessor_bound (code : Array Instr) (pc : Nat) (hi : pc < code.size) :
    seed pc + parents code pc ≤ (Check.Flow.predecessors code)[pc]! := by
  let start := Array.replicate code.size 0
  obtain ⟨size,bound⟩ := fold code start code.toList pc (by simpa [start] using hi)
  rw [Array.foldl_toList] at size bound
  have index : pc < (code.foldl (Check.Flow.countTargets code) start).size := by
    rw [size]; simpa [start] using hi
  have populated : code.isEmpty = false := Bool.eq_false_iff.mpr fun h => by
    have := Array.isEmpty_iff_size_eq_zero.mp h; omega
  unfold Check.Flow.predecessors
  rw [parents_eq]
  simp only [populated,Bool.false_eq_true,if_false]
  rw [bump_eq _ _ _ index]
  simp only [seed]
  by_cases entry : pc = 0 <;> simp only [entry,eq_comm (a := 0),if_true,if_false] at * <;> omega

end ViveProofs.Cost.Admission
