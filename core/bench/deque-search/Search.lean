import Vive.Values.Reference.Operations
import Init.Data.Nat.Bitwise.Lemmas

namespace Vive.Std.DequeSearch
open Vive.Values Vive.Values.Reference

/-- The source keeps the midpoint in the next interval when its predicate holds. -/
def bound (before : Nat → Bool) (pos len : Nat) : Nat :=
  if _ : len = 0 then pos
  else if _ : len = 1 then if before pos then pos + 1 else pos
  else
    let mid := pos + len / 2
    bound before (if before mid then mid else pos) (len - len / 2)
termination_by len
decreasing_by omega

/-- Both lower and upper bound are instances of the same monotone partition.
    The witness is the first position outside the predicate, including len. -/
theorem finds_partition (before : Nat → Bool) (cut : Nat) (pos len : Nat)
    (low : pos ≤ cut) (high : cut ≤ pos + len)
    (partition : ∀ i, pos ≤ i → i < pos + len → (before i = true ↔ i < cut)) :
    bound before pos len = cut := by
  induction len using Nat.strongRecOn generalizing pos with
  | ind len ih =>
    rw [bound]
    split
    · omega
    split
    · have atPos := partition pos (by omega) (by omega)
      cases value : before pos
      · simp [value] at atPos ⊢
        omega
      · simp [value] at atPos ⊢
        omega
    · have mid := partition (pos + len / 2) (by omega) (by omega)
      have smaller : len - len / 2 < len := by omega
      cases value : before (pos + len / 2)
      · simp [value] at mid ⊢
        apply ih _ smaller _ (by omega) (by omega)
        intro i lower upper
        apply partition i (by omega) (by omega)
      · simp [value] at mid ⊢
        apply ih _ smaller _ (by omega) (by omega)
        intro i lower upper
        apply partition i (by omega) (by omega)

/-- Every probe's physical index is its logical offset modulo the ring
    capacity. Representable capacities also keep the unmasked sum in UInt64. -/
theorem probe_position (head_ok : head < 2^bits) (resident : i < len)
    (room : len ≤ 2^bits) (representable : 2^bits ≤ 2^63) :
    (head+i) &&& (2^bits-1) = (head+i) % (2^bits) ∧ head+i < 2^64 := by
  exact ⟨Nat.and_two_pow_sub_one_eq_mod _ _, by omega⟩

/-- The actual Reference primitive used by deque_get borrows the original
    resident and leaves the ring and allocator memory untouched. -/
theorem borrow_original (cells : Array (Option Value)) (n : Nat) (index : UInt64)
    (item : Value) (resident : cells[index.toNat]? = some (some item)) :
    runOp policy #[some (.reference (.indexed n cells)), none] mem (.borrowCell 1 0 (.lit index)) =
      .ok ⟨true, #[some (.reference (.indexed n cells)), some (.reference item)], mem⟩ := by
  simp [runOp, liveAt, readArg, resident, bind, Except.bind, pure, Except.pure]

/-- Pick the run containing the partition using its first element, then search
    at local indices. The empty second run is never probed. -/
def runBound (before : Nat → Bool) (first total : Nat) : Nat :=
  if first < total ∧ before first = true then
    first + bound (fun i => before (first+i)) 0 (total-first)
  else bound before 0 first

theorem runs_find_partition (before : Nat → Bool) (first total cut : Nat)
    (split_ok : first ≤ total) (cut_ok : cut ≤ total)
    (partition : ∀ i, i < total → (before i = true ↔ i < cut)) :
    runBound before first total = cut := by
  unfold runBound
  split
  · rename_i right
    have ltCut := (partition first right.1).mp right.2
    have suffix : bound (fun i => before (first+i)) 0 (total-first) = cut-first := by
      apply finds_partition _ _ _ _ (by omega) (by omega)
      intro i _ upper
      have h := partition (first+i) (by omega)
      constructor
      · intro yes
        have := h.mp yes
        omega
      · intro lt
        exact h.mpr (by omega)
    rw [suffix]
    omega
  · rename_i left
    have leCut : cut ≤ first := by
      by_cases h : first < total
      · by_cases k : first < cut
        · exact False.elim (left ⟨h, (partition first h).mpr k⟩)
        · omega
      · omega
    apply finds_partition _ _ _ _ (by omega) (by omega)
    intro i _ top
    exact partition i (by omega)

/-- The two run intervals address precisely the resident logical indices. In
    the second interval each physical index is strictly before the ring head. -/
theorem run_positions {head cap len i : Nat} (head_ok : head ≤ cap) (fits : len ≤ cap) (inside : i < len) :
    let first := min len (cap-head)
    (i < first → head+i < cap ∧ (head+i) % cap = head+i) ∧
      (first ≤ i → i-first < head ∧ (head+i) % cap = i-first) := by
  dsimp
  constructor
  · intro left
    have h : head+i < cap := by
      have := Nat.min_le_right len (cap-head)
      omega
    exact ⟨h, Nat.mod_eq_of_lt h⟩
  · intro right
    have wraps : cap-head ≤ len := by
      by_cases h : len ≤ cap-head
      · rw [Nat.min_eq_left h] at right
        omega
      · omega
    rw [Nat.min_eq_right wraps] at right ⊢
    have beforeHead : i-(cap-head) < head := by omega
    refine ⟨beforeHead, ?_⟩
    have position : head+i = cap+(i-(cap-head)) := by omega
    rw [position, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- A search over absolute physical indices has the same local cut after
    subtracting the physical start. The storage view can stay open throughout. -/
theorem physical_run_bound (before : Nat → Bool) (base len cut : Nat)
    (inside : cut ≤ len)
    (partition : ∀ j, j < len → (before (base+j) = true ↔ j < cut)) :
    bound before base len - base = cut := by
  have result : bound before base len = base+cut := by
    apply finds_partition _ _ _ _ (by omega) (by omega)
    intro i low high
    have reindex : base + (i-base) = i := by omega
    have h := partition (i-base) (by omega)
    rw [reindex] at h
    constructor
    · intro ok
      have := h.mp ok
      omega
    · intro ok
      exact h.mpr (by omega)
  omega

end Vive.Std.DequeSearch
