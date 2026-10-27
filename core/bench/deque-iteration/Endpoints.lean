import Vive.Values.Reference.Operations

namespace Vive.Values.DequeEndpoints

open Reference

/-- Every offset from the head names the corresponding logical owner, or a
    vacancy outside the live interval. This includes all physical cells. -/
def Segment (bank : Array (Option α)) (head : Nat) (xs : List α) : Prop :=
  xs.length ≤ bank.size ∧
    ∀ i, i < bank.size → bank[(head + i) % bank.size]? = some (xs[i]?)

private theorem residue {head cap i : Nat} (hh : head < cap) (hi : i < cap) :
    (head + i) % cap = if head + i < cap then head + i else head + i - cap := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem distinct {head cap i j : Nat} (hh : head < cap) (hi : i < cap) (hj : j < cap) (ne : i ≠ j) :
    (head + i) % cap ≠ (head + j) % cap := by
  rw [residue hh hi, residue hh hj]
  split <;> split <;> omega

/-- The machine operation used for both head increment and last-slot lookup
    implements ring addition even when its intermediate word wraps. -/
theorem masked_position (cap head offset : UInt64) {k : Nat}
    (power : cap.toNat = 2^k) (fits : k ≤ 64) :
    ((head + offset) &&& (cap - 1)).toNat = (head.toNat + offset.toNat) % cap.toNat := by
  have positive : 0 < cap.toNat := power ▸ Nat.two_pow_pos k
  have h : (1 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr (by simpa using positive)
  rw [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ h, power]
  change (((head.toNat + offset.toNat) % 2^64) &&& (2^k - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fits)]

theorem pop_front (hh : head < bank.size) (valid : Segment bank head (x :: xs)) :
    bank[head]? = some (some x) ∧
      Segment (bank.set! head none) ((head + 1) % bank.size) xs := by
  obtain ⟨len, cells⟩ := valid
  have cap : 0 < bank.size := by omega
  constructor
  · simpa [Nat.mod_eq_of_lt hh] using cells 0 cap
  · simp only [Segment, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    refine ⟨by simpa using Nat.le_trans (Nat.le_succ xs.length) len, ?_⟩
    intro i hi
    rw [Nat.mod_add_mod, show head + 1 + i = head + (i + 1) by omega]
    by_cases inner : i + 1 < bank.size
    · have ne := distinct hh cap inner (by omega : 0 ≠ i + 1)
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hh] at ne
      rw [Array.getElem?_setIfInBounds_ne ne, cells _ inner]
      rfl
    · have last : i + 1 = bank.size := by omega
      rw [last, Nat.add_mod_right, Nat.mod_eq_of_lt hh,
          Array.getElem?_setIfInBounds_self_of_lt hh, List.getElem?_eq_none (by simp at len; omega)]

theorem pop_back (hh : head < bank.size) (valid : Segment bank head (xs ++ [x])) :
    bank[(head + xs.length) % bank.size]? = some (some x) ∧
      Segment (bank.set! ((head + xs.length) % bank.size) none) head xs := by
  obtain ⟨len, cells⟩ := valid
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at len
  have bound : xs.length < bank.size := by omega
  constructor
  · simpa only [List.getElem?_concat_length] using cells xs.length bound
  · simp only [Segment, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    refine ⟨by omega, ?_⟩
    intro i hi
    by_cases same : xs.length = i
    · subst i
      rw [Array.getElem?_setIfInBounds_self_of_lt (Nat.mod_lt _ (by omega)),
          List.getElem?_eq_none (by omega)]
    · rw [Array.getElem?_setIfInBounds_ne (distinct hh bound hi same), cells i hi]
      by_cases inside : i < xs.length
      · rw [List.getElem?_append_left inside]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private def frame (count : Nat) (bank : Array (Option Value)) (held : Option Value := none) : Slots :=
  #[some (.indexed count bank), held]

private def takeStep (mem : Memory) (n : Nat) (bank : Array (Option Value)) (pos : UInt64) :
    Result Effect := do
  let some v := bank[pos.toNat]?.join | return ⟨false, frame n bank, mem⟩
  return ⟨true, frame (n-1) (bank.set! pos.toNat none) v, mem⟩

/-- The existing checked operation transfers the exact resident out of the
    ring. A vacant or out-of-range physical index preserves the whole frame. -/
theorem take_live (policy : RunPolicy) (mem : Memory) (n : Nat) (bank : Array (Option Value))
    (pos : UInt64) (cell : bank[pos.toNat]? = some (some x)) :
    runOp policy (frame n bank) mem (.stake 0 (.lit pos) 1) =
      .ok ⟨true, frame (n-1) (bank.set! pos.toNat none) (some x), mem⟩ := by
  change takeStep mem n bank pos = _
  simp [takeStep, cell, pure, Except.pure]

theorem take_refused (policy : RunPolicy) (mem : Memory) (n : Nat) (bank : Array (Option Value))
    (pos : UInt64) (vacant : bank[pos.toNat]?.join = none) :
    runOp policy (frame n bank) mem (.stake 0 (.lit pos) 1) =
      .ok ⟨false, frame n bank, mem⟩ := by
  change takeStep mem n bank pos = _
  unfold takeStep
  rw [vacant]
  rfl

/-- An actual checked front transfer preserves the whole physical layout of
    the suffix, including the last cell vacated when the head wraps. -/
theorem front_reference (policy : RunPolicy) (mem : Memory) (bank : Array (Option Value))
    (cap head : UInt64) {k : Nat} (capacity : cap.toNat = bank.size)
    (power : cap.toNat = 2^k) (fits : k ≤ 64) (hh : head.toNat < bank.size)
    (valid : Segment bank head.toNat (x :: xs)) :
    runOp policy (frame (xs.length+1) bank) mem (.stake 0 (.lit head) 1) =
      .ok ⟨true, frame xs.length (bank.set! head.toNat none) (some x), mem⟩ ∧
    Segment (bank.set! head.toNat none) (((head + 1) &&& (cap-1)).toNat) xs := by
  have phys := pop_front hh valid
  constructor
  · simpa using take_live policy mem (xs.length+1) bank head phys.1
  · rw [masked_position cap head 1 power fits, capacity]
    exact phys.2

/-- Taking the last slot uses the original head and checked count. Subtraction
    is exact and addition may wrap before the capacity mask. -/
theorem back_reference (policy : RunPolicy) (mem : Memory) (bank : Array (Option Value))
    (cap head len : UInt64) {k : Nat} (capacity : cap.toNat = bank.size)
    (power : cap.toNat = 2^k) (fits : k ≤ 64) (hh : head.toNat < bank.size)
    (size : len.toNat = xs.length+1) (valid : Segment bank head.toNat (xs ++ [x])) :
    let pos := (head + (len-1)) &&& (cap-1)
    runOp policy (frame (xs.length+1) bank) mem (.stake 0 (.lit pos) 1) =
      .ok ⟨true, frame xs.length (bank.set! pos.toNat none) (some x), mem⟩ ∧
    Segment (bank.set! pos.toNat none) head.toNat xs := by
  dsimp only
  have one : (1 : UInt64) ≤ len := UInt64.le_iff_toNat_le.mpr (by simp [size])
  have pos : ((head + (len-1)) &&& (cap-1)).toNat =
      (head.toNat + xs.length) % bank.size := by
    rw [masked_position cap head (len-1) power fits, UInt64.toNat_sub_of_le _ _ one, size, capacity]
    simp
  have phys := pop_back hh valid
  have cell : bank[((head + (len-1)) &&& (cap-1)).toNat]? = some (some x) := by
    rw [pos]
    exact phys.1
  constructor
  · simpa using take_live policy mem (xs.length+1) bank _ cell
  · rw [pos]
    exact phys.2

end Vive.Values.DequeEndpoints
