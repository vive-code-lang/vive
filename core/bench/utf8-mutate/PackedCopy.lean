import Std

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
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  by_cases lower : i < 8*k
  · have left : 64 - 8*k + i < 64 := by omega
    simp [BitVec.getLsbD_append, inside, lower, left]
    rw [BitVec.getLsbD_append]
    simp [left]
  · have right : 64 ≤ 64 - 8*k + i := by omega
    have index : 64 - 8*k + i - 64 = i - 8*k := by omega
    simp [BitVec.getLsbD_append, inside, lower, Nat.not_lt_of_ge right,
      BitVec.getLsbD_ge lo _ right, index]
    rw [BitVec.getLsbD_append]
    simp [Nat.not_lt_of_ge right, index]
    exact (BitVec.getLsbD_eq_getElem (by omega)).symm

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
      x.extractLsb' 0 8 = y.extractLsb' 0 8 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h56, h48, h40, h32, h24, h16, h8, h0⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    let start := i / 8 * 8
    have choices : start = 0 ∨ start = 8 ∨ start = 16 ∨ start = 24 ∨
        start = 32 ∨ start = 40 ∨ start = 48 ∨ start = 56 := by dsimp [start]; omega
    have field : x.extractLsb' start 8 = y.extractLsb' start 8 := by
      rcases choices with h|h|h|h|h|h|h|h <;> simp_all
    have bit := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) field
    have offset : start + i % 8 = i := by dsimp [start]; omega
    simpa only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
      Bool.true_and, offset] using bit

/-- OR-reducing differences skips an equal group without hiding a mismatch. -/
theorem packed_group_equal (a b c d : BitVec 64) :
    ((a ^^^ b) ||| (c ^^^ d)) = 0 ↔ a = b ∧ c = d := by
  exact (BitVec.or_eq_zero_iff (x := a ^^^ b) (y := c ^^^ d)).trans
    (and_congr (BitVec.xor_eq_zero_iff (x := a) (y := b))
      (BitVec.xor_eq_zero_iff (x := c) (y := d)))
