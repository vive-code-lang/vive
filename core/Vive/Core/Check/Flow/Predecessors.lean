-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Targets

/-! The predecessor pass counts incoming edges with multiplicity and
    adds a synthetic predecessor at entry. It may retain extra sites
    to handle a delayed success queued across a refusal backedge. -/
namespace Vive.Core.Check.Flow

/-- The same registrations in visit order, including duplicates. -/
def registered (code : Array Instr) (ins : Instr) : List Nat :=
  foldTargets code ins [] (fun xs dst => xs ++ [dst])

def incoming (code : Array Instr) :=
  (List.range code.size).flatMap fun i => registered code code[i]!

/-- Registration keeps the syntactic edges in order and adds the success
    again exactly when refusal can continue in the same procedure. -/
theorem registered_eq (code : Array Instr) (ins : Instr) :
    registered code ins = ins.successors ++ match ins.successors with
      | [yes,no] => if code[no]? matches some (.jump _) | some (.step ..) then [yes] else []
      | _ => [] := by
  cases ins with
  | step op yes no =>
    cases possible : op.canTakeFailure <;> simp [registered,foldTargets,Instr.successors,Instr.edges,possible]
    cases code[no]? with
    | none => rfl
    | some dst => cases dst <;> rfl
  | _ => rfl

theorem registered_contains (code : Array Instr) (ins : Instr) :
    ins.successors.Sublist (registered code ins) := by
  rw [registered_eq]
  exact List.sublist_append_left ..

private theorem ordered (code : Array Instr) :
    (List.range code.size).map (fun i => code[i]!) = code.toList := by
  apply List.ext_getElem
  · simp
  intro i h _
  simp only [List.length_map,List.length_range] at h
  simp [getElem!_pos code i h]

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

private theorem counted (code : Array Instr) (xs : Array Nat) (ins : Instr) :
    countTargets code xs ins = (registered code ins).foldl bump xs := by
  cases ins with
  | step op yes no =>
    cases possible : op.canTakeFailure <;> simp [countTargets,registered,foldTargets,possible,bump]
    split <;> simp
  | _ => rfl

private theorem flattened (code : Array Instr) (xs : Array Nat) (ins : List Instr) :
    ins.foldl (countTargets code) xs = (ins.flatMap (registered code)).foldl bump xs := by
  induction ins generalizing xs with
  | nil => rfl
  | cons i ins ih => simp [ih,counted,List.foldl_append]

theorem predecessor_count (code : Array Instr) (pc : Nat) (hi : pc < code.size) :
    (predecessors code)[pc]! = (0 :: incoming code).count pc := by
  let start := Array.replicate code.size 0
  have work : code.foldl (countTargets code) start = (incoming code).foldl bump start := by
    rw [←Array.foldl_toList,flattened,←ordered code,List.flatMap_map]
    rfl
  obtain ⟨size,bound⟩ := counts start (incoming code) pc (by simpa [start] using hi)
  rw [← work] at size bound
  have index : pc < (code.foldl (countTargets code) start).size := by
    rw [size]; simpa [start] using hi
  have populated : code.isEmpty = false := Bool.eq_false_iff.mpr fun h => by
    have := Array.isEmpty_iff_size_eq_zero.mp h; omega
  unfold predecessors
  simp only [populated,Bool.false_eq_true,if_false,List.count_cons,beq_iff_eq]
  rw [bump_eq _ _ _ index,bound]
  simp [start,getElem!_def,Array.getElem?_replicate,hi]

/-- Entry, syntactic edge occurrences and delayed-success contributions
    together register at most one input at this instruction. -/
def Single (code : Array Instr) (dst : Nat) := (0 :: incoming code).count dst ≤ 1

private theorem portion {f : Nat → List Nat} {xs : List Nat} (here : i ∈ xs) :
    (f i).count k ≤ (xs.flatMap f).count k := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp here with rfl | h
    · omega
    · have := ih h; omega

theorem Single.portion (one : Single code dst) (hi : i < code.size) :
    (registered code code[i]!).count dst ≤ 1 := by
  have h : (registered code code[i]!).count dst ≤ (incoming code).count dst :=
    Flow.portion (f := fun j => registered code code[j]!) (List.mem_range.mpr hi)
  simp only [Single,List.count_cons] at one
  omega

theorem Single.nonentry (one : Single code dst) (hi : i < code.size) (edge : dst ∈ code[i]!.successors) :
    dst ≠ 0 := by
  intro eq
  subst dst
  have hit : 0 ∈ incoming code := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,(registered_contains ..).subset edge⟩
  have positive := List.count_pos_iff.mpr hit
  simp only [Single,List.count_cons_self] at one
  omega

private theorem same_source {f : Nat → List Nat} {xs : List Nat}
    (one : (xs.flatMap f).count dst ≤ 1) (a : i ∈ xs) (b : j ∈ xs)
    (x : dst ∈ f i) (y : dst ∈ f j) : i = j := by
  induction xs with
  | nil => contradiction
  | cons n xs ih =>
    have left := List.count_pos_iff.mpr x
    have right := List.count_pos_iff.mpr y
    rw [List.flatMap_cons,List.count_append] at one
    rcases List.mem_cons.mp a with rfl | tailA <;> rcases List.mem_cons.mp b with rfl | tailB
    · rfl
    · have h := portion (f := f) (k := dst) tailB; omega
    · have h := portion (f := f) (k := dst) tailA; omega
    · exact ih (by omega) tailA tailB

theorem Single.source (one : Single code dst) (a : i < code.size) (b : j < code.size)
    (x : dst ∈ code[i]!.successors) (y : dst ∈ code[j]!.successors) : i = j := by
  have small : (incoming code).count dst ≤ 1 := by
    simp only [Single,List.count_cons] at one
    omega
  exact same_source small (List.mem_range.mpr a) (List.mem_range.mpr b)
    ((registered_contains ..).subset x) ((registered_contains ..).subset y)

private theorem index_eq {i j : Nat} {xs : List Nat} (one : xs.count dst ≤ 1)
    (x : xs[i]? = some dst) (y : xs[j]? = some dst) : i = j := by
  induction xs generalizing i j with
  | nil => simp at x
  | cons n xs ih =>
    cases i <;> cases j
    · rfl
    · have a : n = dst := Option.some.inj x
      rw [a,List.count_cons_self] at one
      rw [List.getElem?_cons_succ] at y
      have pos := List.count_pos_iff.mpr (List.mem_of_getElem? y)
      omega
    · have a : n = dst := Option.some.inj y
      rw [a,List.count_cons_self] at one
      rw [List.getElem?_cons_succ] at x
      have pos := List.count_pos_iff.mpr (List.mem_of_getElem? x)
      omega
    · apply congrArg Nat.succ
      exact ih (by rw [List.count_cons] at one; omega) x y

theorem Single.unique {u v : Nat} (one : Single code dst) (a : i < code.size) (b : j < code.size)
    (x : code[i]!.successors[u]? = some dst) (y : code[j]!.successors[v]? = some dst) : i = j ∧ u = v := by
  have eq := one.source a b (List.mem_of_getElem? x) (List.mem_of_getElem? y)
  subst j
  have bound := (registered_contains code code[i]!).count_le dst
  exact ⟨rfl,index_eq (Nat.le_trans bound (one.portion a)) x y⟩

/-- When admission sends two children and the second child's input
    remains transient, the first child terminates its path. -/
theorem Single.refusal (one : Single code yes) (i : Nat)
    (fetch : code[i]? = some (.step op yes no)) (possible : op.canTakeFailure)
    (found : code[no]? = some other) : other.successors = [] := by
  obtain ⟨bound,site⟩ := Array.getElem?_eq_some_iff.mp fetch
  have count := one.portion bound
  rw [getElem!_pos code i bound,site] at count
  cases other <;> simp_all [registered,foldTargets,Instr.successors,Instr.edges,List.count_cons]

end Vive.Core.Check.Flow
