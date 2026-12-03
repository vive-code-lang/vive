-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! The specification of a search result is a partition of the selected
    span. The linear definition of its position needs no midpoint, machine
    arithmetic or information about the compiler. -/
namespace Vive.Core.Reference.Library.Search

abbrev Words := Subarray UInt64

def Sorted (xs : Words) : Prop :=
  ∀ i j : Nat, i ≤ j → j < xs.size → xs[i]!.toNat ≤ xs[j]!.toNat

inductive Side where
  | lower | upper
  deriving DecidableEq, Repr

/-- The values strictly before this insertion point. -/
def Side.before (side : Side) (x key : UInt64) : Prop :=
  match side with
  | .lower => x.toNat < key.toNat
  | .upper => x.toNat ≤ key.toNat

instance (side : Side) (x key : UInt64) : Decidable (side.before x key) :=
  match side with
  | .lower => inferInstanceAs (Decidable (x.toNat < key.toNat))
  | .upper => inferInstanceAs (Decidable (x.toNat ≤ key.toNat))

def Side.position (side : Side) (xs : Words) (key : UInt64) : Nat :=
  (List.range xs.size).findIdx (fun i => decide (¬side.before xs[i]! key))

def Side.Boundary (side : Side) (xs : Words) (key : UInt64) (pos : Nat) : Prop :=
  pos ≤ xs.size ∧ ∀ i, i < xs.size → (i < pos ↔ side.before xs[i]! key)

theorem Side.position_le (side : Side) (xs : Words) (key : UInt64) :
    side.position xs key ≤ xs.size := by
  simpa [position] using List.findIdx_le_length (xs := List.range xs.size)
    (p := fun i => decide (¬side.before xs[i]! key))

theorem Side.boundary (side : Side) (sorted : Sorted xs) (key : UInt64) :
    side.Boundary xs key (side.position xs key) := by
  let pos := side.position xs key
  let pred := fun i : Nat => decide (¬side.before xs[i]! key)
  have earlier (i : Nat) (h : i < pos) : side.before xs[i]! key := by
    have f := List.not_of_lt_findIdx (xs := List.range xs.size) (p := pred) h
    simpa [pred] using f
  have atPos (h : pos < xs.size) : ¬side.before xs[pos]! key := by
    have hp : (List.range xs.size).findIdx pred < (List.range xs.size).length := by
      change pos < (List.range xs.size).length
      simpa using h
    have f := List.findIdx_getElem (w := hp)
    simpa [pred, pos, position] using f
  refine ⟨side.position_le xs key, fun i hi => ⟨earlier i, ?_⟩⟩
  intro left
  apply Decidable.byContradiction
  intro h
  change ¬i < pos at h
  have order := sorted pos i (by omega) hi
  have right := atPos (by omega)
  cases side <;> simp only [before] at right left <;> omega

theorem Side.Boundary.unique {side : Side} (a : side.Boundary xs key i) (b : side.Boundary xs key j) :
    i = j := by
  by_cases h : i < j
  · have hi := Nat.lt_of_lt_of_le h b.1
    exact False.elim ((Nat.lt_irrefl i) ((a.2 i hi).mpr ((b.2 i hi).mp h)))
  by_cases h' : j < i
  · have hj := Nat.lt_of_lt_of_le h' a.1
    exact False.elim ((Nat.lt_irrefl j) ((b.2 j hj).mpr ((a.2 j hj).mp h')))
  omega

abbrev lower := Side.lower.position
abbrev upper := Side.upper.position

theorem ordered (sorted : Sorted xs) (key : UInt64) : lower xs key ≤ upper xs key := by
  obtain ⟨n, lo⟩ := Side.lower.boundary sorted key
  obtain ⟨_, hi⟩ := Side.upper.boundary sorted key
  apply Decidable.byContradiction
  intro h
  let j := upper xs key
  change ¬Side.lower.position xs key ≤ j at h
  have inside : j < xs.size := by omega
  have small := (lo j inside).mp (by omega)
  have large : ¬Side.upper.before xs[j]! key := by
    intro ok
    exact Nat.lt_irrefl j ((hi j inside).mpr ok)
  unfold Side.before at small large
  omega

/-- The half-open interval describes every match, including duplicates. -/
theorem member_iff (sorted : Sorted xs) (key : UInt64) (i : Nat) :
    xs[i]? = some key ↔ lower xs key ≤ i ∧ i < upper xs key := by
  obtain ⟨_, lo⟩ := Side.lower.boundary sorted key
  obtain ⟨n, hi⟩ := Side.upper.boundary sorted key
  by_cases inside : i < xs.size
  · have small := lo i inside
    have large := hi i inside
    simp only [Side.before, getElem!_pos xs i inside] at small large
    rw [getElem?_pos xs i inside, Option.some.injEq, ←UInt64.toNat_inj]
    unfold lower upper
    omega
  · rw [getElem?_neg xs i inside]
    unfold upper
    simp only [reduceCtorEq, false_iff]
    omega

theorem found_iff (sorted : Sorted xs) (key : UInt64) :
    lower xs key < upper xs key ↔ ∃ i : Nat, xs[i]? = some key := by
  constructor
  · intro h
    exact ⟨_, (member_iff sorted key _).mpr ⟨Nat.le_refl _, h⟩⟩
  · rintro ⟨i, h⟩
    exact Nat.lt_of_le_of_lt ((member_iff sorted key i).mp h).1 ((member_iff sorted key i).mp h).2

theorem absent (sorted : Sorted xs) (miss : ∀ i : Nat, xs[i]? ≠ some key) :
    lower xs key = upper xs key := by
  have le := ordered sorted key
  apply Nat.le_antisymm le
  apply Decidable.byContradiction
  intro h
  obtain ⟨i, hi⟩ := (found_iff sorted key).mp (by omega)
  exact miss i hi

@[simp] theorem empty (side : Side) (h : xs.size = 0) (key : UInt64) :
    side.position xs key = 0 := by
  have := side.position_le xs key
  omega

end Vive.Core.Reference.Library.Search
