import Std.Tactic.BVDecide

private def headBytes (dest count : Nat) : Nat :=
  if dest % 8 = 0 then 0 else min count (8 - dest % 8)

/-- End fragments and complete words partition exactly the checked count.
    When a whole word follows the prefix, its destination is aligned. -/
theorem packed_copy_partition (dest count : Nat) :
    let first := headBytes dest count
    let rest := count - first
    first + 8 * (rest / 8) + rest % 8 = count ∧
      rest % 8 < 8 ∧ (0 < rest / 8 → (dest + first) % 8 = 0) := by
  by_cases aligned : dest % 8 = 0
  · simp [headBytes, aligned] <;> omega
  · by_cases fits : count ≤ 8 - dest % 8
    · simp [headBytes, aligned, Nat.min_eq_left fits] <;> omega
    · have shorter : 8 - dest % 8 ≤ count := by omega
      simp [headBytes, aligned, Nat.min_eq_right shorter] <;> omega

/-- Every byte offset joins precisely the eight-byte window of the
    concatenated source words. The aligned case is also a whole-word copy. -/
theorem packed_join_bytes (hi lo : BitVec 64) (k : Nat) (below : k < 8) :
    (hi <<< (8*k) ||| lo >>> (64-8*k)) =
      (((hi ++ lo) >>> (64-8*k)).setWidth 64) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst k <;> bv_decide

/-- A partial word at the logical end is already initialized. -/
theorem packed_partial_slot (size live : Nat) (initialized : (size + 7) / 8 ≤ live)
    (partialWord : size % 8 ≠ 0) : size / 8 < live := by omega

/-- The middle begins at or before the first uninitialized word. -/
theorem packed_middle_start (size first live : Nat) (short : first < 8)
    (initialized : (size + 7) / 8 ≤ live) : (size + first) / 8 ≤ live := by omega

/-- Overwrites stay inside the live prefix. When an append follows, it
    begins exactly at that prefix's end. Both parts fit the reservation. -/
theorem packed_live_split (start live count capacity : Nat)
    (within : start ≤ live) (reserved : live ≤ capacity) (fits : start + count ≤ capacity) :
    let used := min (live - start) count
    let added := count - used
    start + used ≤ live ∧ (0 < added → start + used = live) ∧
      live + added = max live (start + count) ∧ live + added ≤ capacity := by
  by_cases overwrite : count ≤ live - start
  · have inside : start + count ≤ live := by omega
    simp [Nat.min_eq_right overwrite, Nat.max_eq_left inside, *]
  · have shorter : live - start ≤ count := by omega
    have past : live ≤ start + count := by omega
    simp [Nat.min_eq_left shorter, Nat.max_eq_right past] <;> omega

/-- Comparing initialized packed words agrees with comparing all eight logical bytes. -/
theorem packed_word_byte_equality (x y : BitVec 64) :
    x = y ↔
      x.extractLsb' 56 8 = y.extractLsb' 56 8 ∧
      x.extractLsb' 48 8 = y.extractLsb' 48 8 ∧
      x.extractLsb' 40 8 = y.extractLsb' 40 8 ∧
      x.extractLsb' 32 8 = y.extractLsb' 32 8 ∧
      x.extractLsb' 24 8 = y.extractLsb' 24 8 ∧
      x.extractLsb' 16 8 = y.extractLsb' 16 8 ∧
      x.extractLsb' 8 8 = y.extractLsb' 8 8 ∧
      x.extractLsb' 0 8 = y.extractLsb' 0 8 := by bv_decide

/-- OR-reducing differences skips an equal group without hiding a mismatch. -/
theorem packed_group_equal (a b c d : BitVec 64) :
    ((a ^^^ b) ||| (c ^^^ d)) = 0 ↔ a = b ∧ c = d := by bv_decide
