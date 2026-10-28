import Vive.Values.Reference.Operations
import Init.Data.Nat.Bitwise.Lemmas

namespace Vive.Std.DequeSuffix
open Vive.Values Vive.Values.Reference

/-- The loop masks once at entry and masks the next physical index after every
    successful take. This gives the same coordinate as the next logical item. -/
theorem next_position (head offset bits : Nat) :
    (((head+offset) &&& (2^bits-1)) + 1) &&& (2^bits-1) =
      (head+(offset+1)) % (2^bits) := by
  simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_add_mod, Nat.add_assoc]

private def coordinate (cap head offset : Nat) : Nat :=
  if head+offset < cap then head+offset else head+offset-cap

private theorem coordinate_mod {cap head offset : Nat} (valid : head < cap) (bounded : offset < cap) :
    coordinate cap head offset = (head+offset) % cap := by
  unfold coordinate
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Every bounded suffix of a representable ring has distinct physical cells,
    and the index sum used before masking fits a machine word. -/
theorem suffix_positions {cap head first count i j : Nat} (valid : head < cap)
    (bounded : first+count ≤ cap) (wordCap : cap ≤ 2^63) (left : i < count) (right : j < count)
    (same : (head+(first+i)) % cap = (head+(first+j)) % cap) :
    i = j ∧ head+(first+i) < 2^64 := by
  rw [← coordinate_mod valid (show first+i < cap by omega),
      ← coordinate_mod valid (show first+j < cap by omega)] at same
  unfold coordinate at same
  repeat' split at same
  all_goals constructor <;> omega

private def afterCells (original : Array (Option Value)) (index : Nat → UInt64) :
    Nat → Array (Option Value)
  | 0 => original
  | k+1 => (afterCells original index k).set! (index k).toNat none

private theorem capacity {original : Array (Option Value)} {index : Nat → UInt64} (k : Nat) : (afterCells original index k).size = original.size := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [afterCells, Array.set!_eq_setIfInBounds] using ih

private theorem outside {original : Array (Option Value)} {index : Nat → UInt64} (k j : Nat) (untouched : ∀ i, i < k → (index i).toNat ≠ j) :
    (afterCells original index k)[j]? = original[j]? := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have different := untouched k (by omega)
    simp [afterCells, Array.set!_eq_setIfInBounds, different, ih (fun i hi => untouched i (by omega))]

private theorem removed {original : Array (Option Value)} {index : Nat → UInt64} (k i : Nat) (inside : i < k) (valid : (index i).toNat < original.size) :
    (afterCells original index k)[(index i).toNat]? = some none := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : (index k).toNat = (index i).toNat
    · have bound : (index i).toNat < (afterCells original index k).size := by rwa [capacity]
      simp [afterCells, Array.set!_eq_setIfInBounds, eq, bound]
    · have earlier : i < k := by
        by_cases same : i = k
        · subst i
          contradiction
        · omega
      simp [afterCells, Array.set!_eq_setIfInBounds, eq, ih earlier]

/-- This is the actual executor's recursive destructor on each selected Value,
    in the same forward order as the source loop. -/
def releases (mem : Memory) (item : Nat → Value) : Nat → Memory
  | 0 => mem
  | k+1 => release (item k) (releases mem item k)

def runSuffix (policy : RunPolicy) (start : Slots) (mem : Memory)
    (index : Nat → UInt64) : Nat → Result Effect
  | 0 => .ok ⟨true, start, mem⟩
  | k+1 => do
    let prev ← runSuffix policy start mem index k
    if !prev.ok then return prev
    let taken ← runOp policy prev.slots prev.mem (.stake 0 (.lit (index k)) 1)
    if !taken.ok then return taken
    runOp policy taken.slots taken.mem (.drop 1)

/-- For distinct occupied positions the original suffix is released in order.
    The retained prefix and all other positions keep their values and the
    backing array keeps its capacity. Empty suffixes preserve all state. -/
theorem truncate_suffix (original : Array (Option Value)) (length count : Nat)
    (index : Nat → UInt64) (item : Nat → Value) (bounded : count ≤ length)
    (resident : ∀ i, i < count → original[(index i).toNat]? = some (some (item i)))
    (distinct : ∀ i j, i < count → j < count → (index i).toNat = (index j).toNat → i = j) :
    ∃ final, runSuffix policy #[some (.indexed length original), none] mem index count =
        .ok ⟨true, #[some (.indexed (length-count) final), none], releases mem item count⟩ ∧
      (length-count)+count = length ∧ final.size = original.size ∧
      (∀ i, i < count → final[(index i).toNat]? = some none) ∧
      (∀ j, (∀ i, i < count → (index i).toNat ≠ j) → final[j]? = original[j]?) := by
  refine ⟨afterCells original index count, ?_, Nat.sub_add_cancel bounded, capacity _, ?_, outside _⟩
  · have execute (k : Nat) (within : k ≤ count) :
        runSuffix policy #[some (.indexed length original), none] mem index k =
          .ok ⟨true, #[some (.indexed (length-k) (afterCells original index k)), none],
            releases mem item k⟩ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have present := resident k (by omega)
        have fresh : ∀ i, i < k → (index i).toNat ≠ (index k).toNat := by
          intro i hi eq
          have := distinct i k (by omega) (by omega) eq
          omega
        have cell : (afterCells original index k)[(index k).toNat]? = some (some (item k)) := by
          rw [outside k _ fresh, present]
        simp [runSuffix, ih (by omega), runOp, readIndexed, liveAt, readArg, cell,
              bind, Except.bind, pure, Except.pure, afterCells, releases, Nat.sub_sub, Nat.add_assoc]
    exact execute count (Nat.le_refl _)
  · intro i hi
    apply removed _ _ hi
    by_cases h : (index i).toNat < original.size
    · exact h
    · have := resident i hi
      rw [getElem?_neg original (index i).toNat h] at this
      contradiction

end Vive.Std.DequeSuffix
