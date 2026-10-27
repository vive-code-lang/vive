import Lean.Elab.Tactic.Omega

namespace Vive.Std.BTreeSetAlgebra

/-- `tree_words` admits an entry capacity only if its degree-five node
    allocation fits a word. Cursor counts never exceed their tree's capacity. -/
def admissible (capacity : Nat) : Prop :=
  capacity / 4 + 3 ≤ 922337203685477580

/-- The union and symmetric-difference upper bound is representable even
    when both sets are at the largest individually admitted capacity. -/
theorem finite_sum {n m a b : Nat} (left : n ≤ a) (right : m ≤ b)
    (ca : admissible a) (cb : admissible b) : n + m < 18446744073709551616 := by
  unfold admissible at ca cb
  omega

/-- At any merge position, the two remaining sets partition into left-only,
    shared and right-only keys. These are the bounds returned by the four
    operators before either subsequent next or a fork. -/
theorem merge_bounds (x common y : Nat) :
    let n := x + common
    let m := y + common
    max n m ≤ x + common + y ∧ x + common + y ≤ n + m ∧
    common ≤ min n m ∧ n - m ≤ x ∧ x ≤ n ∧ x + y ≤ n + m := by
  dsimp
  exact ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega,
    Nat.le_min.mpr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩

/-- A difference in search mode can exclude at most the size of the
    untraversed lookup set, including after an arbitrary number of steps. -/
theorem search_difference {remaining rejected possible : Nat} (excluded : rejected ≤ possible)
    (present : rejected ≤ remaining) :
    remaining - possible ≤ remaining - rejected ∧ remaining - rejected ≤ remaining := by
  omega

/-- The touching-endpoint difference skips exactly one pending member. Its
    word decrement is used only while that member still belongs to the tail. -/
theorem omit_endpoint (kept : Nat) : (kept + 1) - 1 = kept := by omega

end Vive.Std.BTreeSetAlgebra
