-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! The chart traverses a finite graph of token choices. Ordinary source
gives each position one successor. A mixed source additionally offers a
pair of closer tokens at a right-shift spelling. -/
namespace ViveProofs.Grammar

abbrev Steps (α : Type) := Array (List (Nat × α))

inductive Path (steps : Steps α) : Nat → List α → Nat → Prop where
  | nil : Path steps i [] i
  | cons (edge : (j,x) ∈ steps[i]?.getD []) (tail : Path steps j xs k) : Path steps i (x::xs) k

theorem Path.append (left : Path steps i xs j) (right : Path steps j ys k) : Path steps i (xs ++ ys) k := by
  induction left with
  | nil => exact right
  | cons edge _ ih => exact .cons edge (ih right)

theorem Path.split {xs ys : List α} (both : Path steps i (xs ++ ys) k) :
    ∃ j, Path steps i xs j ∧ Path steps j ys k := by
  induction xs generalizing i with
  | nil => exact ⟨i,.nil,both⟩
  | cons x xs ih =>
    cases both with
    | cons edge tail =>
      obtain ⟨j,left,right⟩ := ih tail
      exact ⟨j,.cons edge left,right⟩

theorem Path.one (p : Path steps i [x] j) : (j,x) ∈ steps[i]?.getD [] := by
  cases p with
  | cons edge tail => cases tail; exact edge

theorem Path.empty (p : Path steps i [] j) : i = j := by cases p; rfl

def Steps.positions (steps : Steps α) := 0 :: steps.toList.flatMap (·.map Prod.fst)

theorem Path.position (p : Path steps i xs j) (start : i ∈ Steps.positions steps) :
    j ∈ Steps.positions steps := by
  induction p with
  | nil => exact start
  | @cons i j x xs k edge _ ih =>
    apply ih
    cases h : steps[i]? with
    | none => simp [h] at edge
    | some edges =>
      simp [h] at edge
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨edges, List.mem_of_getElem? (by simpa using h), List.mem_map.mpr ⟨_,edge,rfl⟩⟩)

def linear (xs : List α) : Steps α := xs.toArray.mapIdx fun i x => [(i+1,x)]

@[simp] theorem size_linear (xs : List α) : (linear xs).size = xs.length := by simp [linear]

private theorem edge_linear (xs : List α) (i j : Nat) (x : α) :
    (j,x) ∈ (linear xs)[i]?.getD [] ↔ xs[i]? = some x ∧ j = i+1 := by
  cases h : xs[i]? <;> simp [linear, h, eq_comm, and_comm]

private theorem path_linear {xs : List α} (p : Path (linear xs) i ys j) :
    xs.drop i = ys ++ xs.drop j := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    obtain ⟨got, rfl⟩ := (edge_linear ..).mp e
    obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp got
    rw [List.drop_eq_getElem_cons bound, ih]
    rfl

private theorem linear_drop (xs : List α) (i : Nat) (h : i ≤ xs.length) :
    Path (linear xs) i (xs.drop i) xs.length := by
  by_cases bound : i < xs.length
  · rw [List.drop_eq_getElem_cons bound]
    exact .cons ((edge_linear ..).mpr ⟨by simp [bound], rfl⟩) (linear_drop xs (i+1) bound)
  · have eq : i = xs.length := by omega
    subst i
    rw [List.drop_length]
    exact .nil
termination_by xs.length - i

theorem path_linear_iff : Path (linear xs) 0 ys (linear xs).size ↔ ys = xs := by
  constructor
  · intro p
    simpa using (path_linear p).symm
  · rintro rfl
    simpa using linear_drop ys 0 (Nat.zero_le _)

end ViveProofs.Grammar
