import Vive.Values.Reference.Operations

namespace Vive.Std.DequeDrain
open Vive.Values Vive.Values.Reference

private def slot (cap head offset : Nat) := (head + offset) % cap

/-- With a shorter prefix, a new head describes the moved prefix and the
    unmoved suffix in precisely their original logical order, even at wrap. -/
theorem advance_head (cap head lo hi i : Nat) (valid : lo ≤ hi)
    (survives : i < lo ∨ hi ≤ i) :
    slot cap (slot cap head (hi - lo)) (if i < lo then i else i - (hi - lo)) =
      slot cap head (if i < lo then i + (hi - lo) else i) := by
  simp only [slot, Nat.mod_add_mod]
  split <;> rename_i branch
  · congr 1
    omega
  · congr 1
    omega

/-- A backward prefix move writes either into the original gap or into a
    position already vacated by a prior iteration. -/
theorem prefix_destination {lo hi i : Nat} (width : lo < hi) (left : i < lo) :
    i < i + (hi - lo) ∧
    ((lo ≤ i + (hi - lo) ∧ i + (hi - lo) < hi) ∨ i + (hi - lo) < lo) := by
  omega

/-- A forward suffix move has the same property in the opposite direction. -/
theorem suffix_destination {lo hi i : Nat} (width : lo < hi) (right : hi ≤ i) :
    i - (hi - lo) < i ∧
    ((lo ≤ i - (hi - lo) ∧ i - (hi - lo) < hi) ∨ hi ≤ i - (hi - lo)) := by
  omega

/-- After all removals the native slot count is the number of survivors.
    Subtracting the prefix length recovers the suffix length. -/
theorem move_count {lo hi n : Nat} (valid : lo ≤ hi) (fits : hi ≤ n) :
    let suffix := (n - (hi - lo)) - lo
    (if lo < suffix then lo else suffix) = min lo (n - hi) := by
  dsimp only
  have tailSize : n - (hi - lo) - lo = n - hi := by omega
  rw [tailSize]
  split <;> omega

/-- A successful pop from either end takes the selected original exactly once.
    At exhaustion the two indices meet, so the source never decrements zero. -/
theorem yield_end {front back : Nat} (pending : front < back) :
    front ≤ back - 1 ∧ back - 1 < back ∧
    (back - 1) - front = (back - front) - 1 ∧
    back - (front + 1) = (back - front) - 1 := by
  omega

#print axioms advance_head
#print axioms prefix_destination
#print axioms suffix_destination
#print axioms move_count
#print axioms yield_end
end Vive.Std.DequeDrain
