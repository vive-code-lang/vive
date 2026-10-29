import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega

namespace Vive.Std.DequeExact

private def physical (cap head offset : Nat) : Nat :=
  if head + offset < cap then head + offset else head + offset - cap

/-- A single subtraction implements ring indexing for every capacity. -/
theorem wrapped_position (head offset cap : Nat) (valid : head < cap) (bounded : offset ≤ cap) :
    physical cap head offset = (head + offset) % cap := by
  unfold physical
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Copying the low run above the old end preserves every logical index. -/
theorem lift_prefix (head cap next len i : Nat) (valid : head < cap) (room : len ≤ cap)
    (growing : cap < next) (fits : len - (cap - head) ≤ next - cap) (inside : i < len) :
    physical next head i =
      (if physical cap head i < head then cap + physical cap head i else physical cap head i) := by
  unfold physical
  repeat' first | split
  all_goals omega

/-- A small extension can leave the moved suffix overlapping its old positions. -/
theorem lift_suffix (head cap next len i : Nat) (valid : head < cap) (room : len ≤ cap)
    (growing : cap < next) (inside : i < len) :
    physical next (head + (next - cap)) i =
      (if physical cap head i < head then physical cap head i else physical cap head i + (next - cap)) := by
  unfold physical
  repeat' first | split
  all_goals omega

/-- In descending order any destination inside the old suffix is already vacant. -/
theorem tail_destination (head cap next pos : Nat) (valid : head ≤ pos) (resident : pos < cap)
    (growing : cap < next) :
    let dest := pos + (next - cap)
    dest < next ∧ (cap ≤ dest ∨ (head ≤ dest ∧ pos < dest ∧ dest < cap)) := by
  dsimp
  omega

/-- At a descending cut, higher suffix elements have moved by `gap`.
    Their original, non-overwritten cells are vacant. -/
private def suffixState (old : Nat → Option α) (cap gap cut i : Nat) : Option α :=
  if cut + gap ≤ i ∧ i < cap + gap then old (i - gap)
  else if cut ≤ i ∧ i < cap then none
  else old i

/-- Every individual move has a live original source and a vacant destination.
    The post-state at the next cut changes only those two custody slots. -/
theorem suffix_move (old : Nat → Option α) (cap gap pos : Nat) (held : α)
    (source : old pos = some held) (resident : pos < cap) (growth : 0 < gap)
    (outside : ∀ i, cap ≤ i → old i = none) :
    let before := suffixState old cap gap (pos + 1)
    before pos = some held ∧ before (pos + gap) = none ∧
      ∀ i, suffixState old cap gap pos i =
        if i = pos + gap then before pos else if i = pos then none else before i := by
  dsimp only
  have original : suffixState old cap gap (pos + 1) pos = some held := by
    simp [suffixState, show ¬(pos + 1 + gap ≤ pos) by omega,
      show ¬(pos + 1 ≤ pos) by omega, source]
  have vacant : suffixState old cap gap (pos + 1) (pos + gap) = none := by
    by_cases inside : pos + gap < cap
    · simp [suffixState, show ¬ (pos + 1 + gap ≤ pos + gap) by omega,
        show pos + 1 ≤ pos + gap by omega, inside]
    · simp [suffixState, show ¬ (pos + 1 + gap ≤ pos + gap) by omega,
        inside, outside (pos + gap) (by omega)]
  refine ⟨original, vacant, ?_⟩
  intro i
  by_cases dest : i = pos + gap
  · subst i
    rw [if_pos rfl, original]
    simp [suffixState, show pos + gap < cap + gap by omega, source]
  by_cases src : i = pos
  · subst i
    simp [suffixState, dest, show ¬(pos + gap ≤ pos) by omega, resident]
  have unchangedSrc : (pos ≤ i) = (pos + 1 ≤ i) := propext (by omega)
  have unchangedDst : (pos + gap ≤ i) = (pos + 1 + gap ≤ i) := propext (by omega)
  simp [suffixState, src, dest, unchangedSrc, unchangedDst]

#print axioms wrapped_position
#print axioms lift_prefix
#print axioms lift_suffix
#print axioms tail_destination
#print axioms suffix_move
end Vive.Std.DequeExact
