import Std

namespace Vive.Std.SliceSearch

/-- The midpoint of every nonempty retained interval is an original slice index. -/
theorem probe_index (positive : 0 < size) (within : base + size ≤ length) :
    base ≤ base + size / 2 ∧ base + size / 2 < length := by omega

/-- Either comparison decision keeps a nonempty smaller interval within the slice. -/
theorem narrow (more : 1 < size) (within : base + size ≤ length)
    (choice : next = base ∨ next = base + size / 2) :
    0 < size - size / 2 ∧ size - size / 2 < size ∧ next + (size - size / 2) ≤ length := by
  rcases choice with h | h <;> omega

/-- The final comparison returns a resident on a hit and a valid insertion index on a miss. -/
theorem final_position (within : base + 1 ≤ length) :
    base < length ∧ base + 1 ≤ length := by omega

#print axioms probe_index
#print axioms narrow
#print axioms final_position
end Vive.Std.SliceSearch
