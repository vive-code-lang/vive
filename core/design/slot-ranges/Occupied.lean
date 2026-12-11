import Vive.Core.IndexedBuffer
import Vive.Core.Reference.Operations

/-! A library describes exactly where its live elements are. Its description
    may wrap, contain holes, or change after moving an element. -/
namespace Vive.Core.SlotRanges

open Reference

def Describes (cells : Array (Option α)) (live : Nat → Prop) : Prop :=
  ∀ i, live i ↔ ∃ x, cells[i]? = some (some x)

private theorem resident_bound {cells : Array (Option α)} (h : cells[i]? = some (some x)) :
    i < cells.size := by
  by_cases inside : i < cells.size
  · exact inside
  · simp [getElem?_neg cells i inside] at h

private theorem vacant {cells : Array (Option α)} (fit : i < cells.size)
    (absent : ¬ ∃ x, cells[i]? = some (some x)) : cells[i]? = some none := by
  rw [getElem?_pos cells i fit] at absent ⊢
  cases h : cells[i] with
  | none => rfl
  | some x => exact False.elim (absent ⟨x, by simp [h]⟩)

/-- A successful move vacates precisely its source and fills precisely its
    destination. All other positions keep their library-defined meaning. -/
theorem move_layout {cells : Array (Option α)} {live : Nat → Prop}
    (layout : Describes cells live) (resident : live src)
    (room : dst < cells.size) (hole : ¬live dst) :
    ∃ x, cells[src]? = some (some x) ∧ cells[dst]? = some none ∧
      Describes ((cells.set! src none).set! dst (some x))
        (fun i => i = dst ∨ (live i ∧ i ≠ src)) := by
  obtain ⟨x, found⟩ := (layout src).mp resident
  have distinct : src ≠ dst := fun equal => hole (equal ▸ resident)
  have fits := resident_bound found
  refine ⟨x, found, vacant room (fun h => hole ((layout dst).mpr h)), ?_⟩
  intro i
  by_cases target : i = dst
  · subst i
    simp [Array.getElem?_setIfInBounds, room]
  by_cases source : i = src
  · subst i
    simp [Array.getElem?_setIfInBounds, distinct, Ne.symm distinct, fits]
  simpa [Array.getElem?_setIfInBounds, source, Ne.symm source, target, Ne.symm target]
    using layout i

private def bank (count : Nat) (cells : Array (Option Value)) : Slots :=
  #[some (.indexed count cells)]

private def moveStep (mem : Memory) (count : Nat) (cells : Array (Option Value))
    (src dst : UInt64) : Result Effect := do
  let slots := bank count cells
  let some x := cells[src.toNat]?.join | return ⟨false, slots, mem⟩
  let some none := cells[dst.toNat]? | return ⟨false, slots, mem⟩
  return ⟨true, slots.set! 0 (some (.indexed count ((cells.set! src.toNat none).set! dst.toNat (some x)))), mem⟩

private theorem moveStep_eq (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (src dst : UInt64) :
    runOp policy (bank count cells) mem (.smove 0 (.lit src) 0 (.lit dst)) =
      moveStep mem count cells src dst := rfl

/-- Run the actual checked storage operation with that backing as its only
    local. The payload stays whole and the allocation state stays unchanged. -/
theorem reference_move (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (src dst : UInt64) (x : Value)
    (resident : cells[src.toNat]? = some (some x))
    (hole : cells[dst.toNat]? = some none) :
    runOp policy (bank count cells) mem (.smove 0 (.lit src) 0 (.lit dst)) =
      .ok ⟨true, (bank count cells).set! 0
        (some (.indexed count ((cells.set! src.toNat none).set! dst.toNat (some x)))), mem⟩ := by
  rw [moveStep_eq]
  simp [moveStep, resident, hole, pure, Except.pure]

/-- The sparse-gap loop may ignore the failed move at an empty source.
    Even an out-of-range source keeps the original frame and allocation state. -/
theorem missing_source (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (src dst : UInt64) {live : Nat → Prop}
    (layout : Describes cells live) (missing : ¬live src.toNat) :
    runOp policy (bank count cells) mem (.smove 0 (.lit src) 0 (.lit dst)) =
      .ok ⟨false, bank count cells, mem⟩ := by
  have empty : cells[src.toNat]?.join = none := by
    cases h : cells[src.toNat]? with
    | none => rfl
    | some payload =>
      cases payload with
      | none => rfl
      | some x => exact False.elim (missing ((layout _).mpr ⟨x, h⟩))
  rw [moveStep_eq]
  simp only [moveStep, empty]
  rfl

/-- No position can simultaneously supply the live source and vacant
    destination required by a move in the same backing. -/
theorem same_slot_refuses (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (i : UInt64) :
    runOp policy (bank count cells) mem (.smove 0 (.lit i) 0 (.lit i)) =
      .ok ⟨false, bank count cells, mem⟩ := by
  rw [moveStep_eq]
  cases h : cells[i.toNat]? with
  | none => simp [moveStep, h, pure, Except.pure]
  | some cell => cases cell <;> simp [moveStep, h, pure, Except.pure]

private def ticketFrame (count : Nat) (cells : Array (Option Value)) : Slots :=
  #[some (.indexed count cells), none]

private def takeStep (mem : Memory) (count : Nat) (cells : Array (Option Value))
    (idx : UInt64) : Result Effect := do
  let slots := ticketFrame count cells
  let some x := cells[idx.toNat]?.join | return ⟨false, slots, mem⟩
  let table := Value.indexed (count-1) (cells.set! idx.toNat none)
  return ⟨true, (slots.set! 0 table).set! 1 x, mem⟩

private theorem takeStep_eq (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (idx : UInt64) :
    runOp policy (ticketFrame count cells) mem (.stake 0 (.lit idx) 1) =
      takeStep mem count cells idx := rfl

/-- An open entry transfers the whole value to its ticket. The remaining
    backing has one additional hole even when another occupied run wraps. -/
theorem take_resident (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (idx : UInt64) {live : Nat → Prop}
    (layout : Describes cells live) (resident : live idx.toNat) :
    ∃ x, runOp policy (ticketFrame count cells) mem (.stake 0 (.lit idx) 1) =
      .ok ⟨true, ((ticketFrame count cells).set! 0
        (some (.indexed (count-1) (cells.set! idx.toNat none)))).set! 1 (some x), mem⟩ ∧
      Describes (cells.set! idx.toNat none) (fun i => live i ∧ i ≠ idx.toNat) := by
  obtain ⟨x, found⟩ := (layout _).mp resident
  refine ⟨x, ?_, ?_⟩
  · rw [takeStep_eq]
    simp [takeStep, found, pure, Except.pure]
  · intro i
    by_cases same : i = idx.toNat
    · subst i
      simp [Array.getElem?_setIfInBounds, resident_bound found]
    · simpa [Array.getElem?_setIfInBounds, same, Ne.symm same] using layout i

/-- One wrapped live interval has a suffix and a prefix in physical order. -/
def wrapped (capacity head stop i : Nat) : Prop :=
  (head ≤ i ∧ i < capacity) ∨ i < stop

theorem wrapped_front (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (head : UInt64) (stop : Nat)
    (fits : head.toNat < cells.size) (layout : Describes cells (wrapped cells.size head.toNat stop)) :
    ∃ x, runOp policy (ticketFrame count cells) mem (.stake 0 (.lit head) 1) =
      .ok ⟨true, ((ticketFrame count cells).set! 0
        (some (.indexed (count-1) (cells.set! head.toNat none)))).set! 1 (some x), mem⟩ ∧
      Describes (cells.set! head.toNat none) (fun i => wrapped cells.size head.toNat stop i ∧ i ≠ head.toNat) :=
  take_resident policy mem count cells head layout (Or.inl ⟨Nat.le_refl _, fits⟩)

/-- Two valid backing arrays with the same capacity and resident count
    disagree on admission. A count-only optimization would lose an owner. -/
example (policy : RunPolicy) (mem : Memory) (x y : Value) :
    (runOp policy (ticketFrame 2 #[some y, some x, none, none]) mem (.stake 0 (.lit 1) 1) =
      .ok ⟨true, #[some (.indexed 1 #[some y, none, none, none]), some x], mem⟩) ∧
    (runOp policy (ticketFrame 2 #[some y, none, some x, none]) mem (.stake 0 (.lit 1) 1) =
      .ok ⟨false, ticketFrame 2 #[some y, none, some x, none], mem⟩) := ⟨rfl, rfl⟩

/-! In `std/sparse_gap.vive`, the untouched prefix lies below the current
    frontier. Original cells at and above it have moved right by `width`.
    Either region may itself contain holes. -/
def shifting (original : Nat → Prop) (front width i : Nat) : Prop :=
  (i < front ∧ original i) ∨ (front + width ≤ i ∧ original (i - width))

/-- The checked library computes `target = pos + (count - cap)` in machine
    words. Growing to a representable count puts this sum inside the new
    backing even at the top of the word domain. -/
theorem target_word (pos cap count : UInt64) (inside : pos < cap) (grow : cap < count) :
    (pos + (count - cap)).toNat = pos.toNat + (count.toNat - cap.toNat) ∧
    (pos + (count - cap)).toNat < count.toNat := by
  have lo := UInt64.lt_iff_toNat_lt.mp inside
  have hi := UInt64.lt_iff_toNat_lt.mp grow
  have limit := UInt64.toNat_lt count
  have sum : pos.toNat + (count.toNat - cap.toNat) < 2^64 := by omega
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
    Nat.mod_eq_of_lt sum]
  exact ⟨rfl, by omega⟩

theorem after_reserve (old : Array (Option α)) (width : Nat) :
    Describes (IndexedBuffer.extend old (old.size + width) none)
      (shifting (fun i => ∃ x, old[i]? = some (some x)) old.size width) := by
  intro i
  by_cases before : i < old.size
  · have outside : ¬old.size + width ≤ i := by omega
    simp [shifting, before, outside, IndexedBuffer.extend_old old none before]
  by_cases fits : i < old.size + width
  · have outside : ¬old.size + width ≤ i := by omega
    simp [shifting, before, outside, IndexedBuffer.extend_new old none (Nat.le_of_not_gt before) fits]
  · have size : (IndexedBuffer.extend old (old.size + width) none).size = old.size + width := by
      simp [IndexedBuffer.extend]
    have tail : ¬ i - width < old.size := by omega
    simp [shifting, before, getElem?_neg old (i-width) tail,
      getElem?_neg (IndexedBuffer.extend old (old.size + width) none) i (by simpa [size] using fits)]

private theorem advance (original : Nat → Prop) (src width i : Nat) (positive : 0 < width) :
    shifting original src width i ↔
      (i = src + width ∧ original src) ∨ (i ≠ src ∧ shifting original (src+1) width i) := by
  by_cases source : i = src
  · subst i
    simp [shifting, show ¬src + width ≤ src by omega, show src ≠ src + width by omega]
  by_cases target : i = src + width
  · subst i
    simp [shifting, source, show ¬src + width < src+1 by omega,
      show ¬src+1+width ≤ src+width by omega, show ¬src+width < src by omega]
  have low : i < src ↔ i < src+1 := by omega
  have high : src + width ≤ i ↔ src+1+width ≤ i := by omega
  simp [shifting, source, target, low, high]

/-- One descending iteration of the actual machine operation. The destination
    is necessarily vacant. Success depends only on the original source cell.
    Both ordinary exits establish the same invariant for the next iteration. -/
theorem sparse_gap_step (policy : RunPolicy) (mem : Memory) (count : Nat)
    (cells : Array (Option Value)) (original : Nat → Prop) (src dst : UInt64)
    (width : Nat) (positive : 0 < width) (target : dst.toNat = src.toNat + width)
    (room : dst.toNat < cells.size) (layout : Describes cells (shifting original (src.toNat+1) width)) :
    ∃ (ok : Bool) (updated : Array (Option Value)),
      runOp policy (bank count cells) mem (.smove 0 (.lit src) 0 (.lit dst)) =
        .ok ⟨ok, bank count updated, mem⟩ ∧
      Describes updated (shifting original src.toNat width) ∧ (ok = true ↔ original src.toNat) := by
  have vacantTarget : ¬shifting original (src.toNat+1) width dst.toNat := by
    intro h
    rcases h with ⟨before, _⟩ | ⟨after, _⟩ <;> omega
  by_cases present : original src.toNat
  · have resident : shifting original (src.toNat+1) width src.toNat :=
      Or.inl ⟨Nat.lt_succ_self _, present⟩
    obtain ⟨x, found, hole, result⟩ := move_layout layout resident room vacantTarget
    refine ⟨true, _, reference_move policy mem count cells src dst x found hole, ?_, by simp [present]⟩
    intro i
    rw [← result i, advance original _ _ _ positive, target]
    simp [present, and_comm]
  · have absent : ¬shifting original (src.toNat+1) width src.toNat := by
      rintro (⟨_, h⟩ | ⟨outside, _⟩)
      · exact present h
      · omega
    refine ⟨false, cells, missing_source policy mem count cells src dst layout absent, ?_, by simp [present]⟩
    intro i
    rw [← layout i, advance original _ _ _ positive]
    by_cases source : i = src.toNat
    · subst i
      simp [present, absent]
    · simp [present, source]

end Vive.Core.SlotRanges
