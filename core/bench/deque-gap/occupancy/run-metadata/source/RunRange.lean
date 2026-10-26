import Vive.Values.Run

namespace Vive.Values.RunRange

/-- A cell at offset less than the live length from the first physical cell. -/
def live (cap first len i : Nat) : Prop :=
  i < cap ∧ ((first ≤ i ∧ i - first < len) ∨ (i < first ∧ cap - first + i < len))

def tail (cap first len : Nat) : Nat :=
  if len < cap - first then first + len else len - (cap - first)

def prev (cap i : Nat) : Nat := if i = 0 then cap - 1 else i - 1
def next (cap i : Nat) : Nat := if i + 1 = cap then 0 else i + 1

theorem empty : ¬live cap first 0 i := by simp [live]
theorem full (fit : first < cap) : live cap first cap i ↔ i < cap := by
  unfold live
  omega

theorem append (fit : first < cap) (room : len < cap) :
    live cap first (len+1) i ↔ i = tail cap first len ∨ live cap first len i := by
  unfold tail live
  split <;> omega

theorem prepend (fit : first < cap) (room : len < cap) :
    live cap (prev cap first) (len+1) i ↔ i = prev cap first ∨ live cap first len i := by
  unfold prev live
  split <;> omega

theorem popFirst (fit : first < cap) (used : 0 < len) (bound : len ≤ cap) :
    live cap (next cap first) (len-1) i ↔ live cap first len i ∧ i ≠ first := by
  unfold next live
  split <;> omega

theorem popLast (fit : first < cap) (used : 0 < len) (bound : len ≤ cap) :
    live cap first (len-1) i ↔ live cap first len i ∧ i ≠ prev cap (tail cap first len) := by
  unfold tail prev live
  split <;> split <;> omega

theorem popFull (hit : slot < cap) :
    live cap (next cap slot) (cap-1) i ↔ i < cap ∧ i ≠ slot := by
  rw [popFirst hit (by omega) (by omega), full hit]

/-- Growing an unwrapped occupied run preserves exactly the old live cells. -/
theorem growStraight (fit : first < cap) (room : len ≤ cap - first) (grows : cap ≤ newCap) :
    live newCap first len i ↔ live cap first len i := by
  unfold live
  omega

/-- The two memset spans used when materializing a run encode exactly its cells.
    Their old-capacity bounds also keep the freshly reserved suffix vacant. -/
theorem flags (fit : first < cap) (bound : len ≤ cap) :
    live cap first len i ↔
      (first ≤ i ∧ i < first + min len (cap - first)) ∨ i < len - min len (cap - first) := by
  unfold live
  by_cases fits : len ≤ cap - first
  · rw [Nat.min_eq_left fits]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

end Vive.Values.RunRange
