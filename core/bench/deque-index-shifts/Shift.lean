import Vive.Values.Reference.Operations

namespace Vive.Std.DequeShift
open Vive.Values Vive.Values.Reference

/-- Actual Reference moves pass the vacancy from the destination to the source. -/
theorem move_hole (cells : Array (Option Value)) (source hole : UInt64) (item : Value)
    (resident : cells[source.toNat]? = some (some item)) (vacancy : cells[hole.toNat]? = some none) :
    runOp policy #[some (.indexed count cells)] mem (.smove 0 (.lit source) 0 (.lit hole)) =
      .ok ⟨true, #[some (.indexed count ((cells.set! source.toNat none).set! hole.toNat (some item)))], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, resident, vacancy, bind, Except.bind, pure, Except.pure]

private theorem move_cell {cells : Array (Option α)} (resident : cells[src]? = some (some item))
    (vacant : cells[dst]? = some none) (different : src ≠ dst) :
    let moved := (cells.set! src none).set! dst (some item)
    moved[src]? = some none ∧ moved[dst]? = some (some item) ∧
      ∀ j, src ≠ j → dst ≠ j → moved[j]? = cells[j]? := by
  obtain ⟨hs, _⟩ := Array.getElem?_eq_some_iff.mp resident
  obtain ⟨hd, _⟩ := Array.getElem?_eq_some_iff.mp vacant
  refine ⟨?_, ?_, ?_⟩
  · simp [Array.set!_eq_setIfInBounds, Ne.symm different, hs]
  · simp [Array.set!_eq_setIfInBounds, hd]
  · intro j hs' hd'
    simp [Array.set!_eq_setIfInBounds, hs', hd']

/-- path 0 is the removed element's cell. Each remaining path entry is the next
    live cell on the chosen side, in traversal order. -/
def walk (policy : RunPolicy) (mem : Memory) (start : Slots) (path : Nat → UInt64) :
    Nat → Result Effect
  | 0 => .ok ⟨true, start, mem⟩
  | k+1 => do
    let prev ← walk policy mem start path k
    if !prev.ok then return prev
    runOp policy prev.slots prev.mem (.smove 0 (.lit (path (k+1))) 0 (.lit (path k)))

/-- At every step there is one hole, the completed prefix contains the original
    payloads, and all positions outside the visited prefix retain their values. -/
theorem walk_prefix (initial : Array (Option Value)) (path : Nat → UInt64) (items : Nat → Value)
    (unique : ∀ i j, i ≤ length → j ≤ length → (path i).toNat = (path j).toNat → i = j)
    (vacant : initial[(path 0).toNat]? = some none)
    (resident : ∀ i, i < length → initial[(path (i+1)).toNat]? = some (some (items i)))
    (k : Nat) (within : k ≤ length) :
    ∃ cells, walk policy mem #[some (.indexed count initial)] path k =
        .ok ⟨true, #[some (.indexed count cells)], mem⟩ ∧
      cells[(path k).toNat]? = some none ∧
      (∀ i, i < k → cells[(path i).toNat]? = some (some (items i))) ∧
      (∀ j, (∀ i, i ≤ k → (path i).toNat ≠ j) → cells[j]? = initial[j]?) := by
  induction k with
  | zero =>
    exact ⟨initial, rfl, vacant, by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨cells, ran, hole, written, outside⟩ := ih (by omega)
    have distinct (i j : Nat) (hi : i ≤ length) (hj : j ≤ length) (ne : i ≠ j) :
        (path i).toNat ≠ (path j).toNat := fun eq => ne (unique i j hi hj eq)
    have fresh : cells[(path (k+1)).toNat]? = some (some (items k)) := by
      rw [outside _ (fun i hi => distinct i (k+1) (by omega) within (by omega))]
      exact resident k (by omega)
    obtain ⟨next, filled, frame⟩ := move_cell fresh hole (distinct (k+1) k within (by omega) (by omega))
    refine ⟨_, ?_, next, ?_, ?_⟩
    · simp only [walk, ran, bind, Except.bind]
      exact move_hole (policy := policy) cells (path (k+1)) (path k) (items k) fresh hole
    · intro i hi
      by_cases eq : i = k
      · subst i; exact filled
      · rw [frame _ (distinct (k+1) i within (by omega) (by omega))
                    (distinct k i (by omega) (by omega) (by omega))]
        exact written i (by omega)
    · intro j unseen
      rw [frame _ (unseen (k+1) (by omega)) (unseen k (by omega))]
      exact outside j (fun i hi => unseen i (by omega))

private def slot (cap head offset : Nat) : Nat :=
  if head + offset < cap then head + offset else head + offset - cap

private theorem slot_injective (hi : i < cap) (hj : j < cap)
    (same : slot cap head i = slot cap head j) : i = j := by
  unfold slot at same
  repeat' split at same
  all_goals omega

/-- Both choices of path in remove visit distinct cells in a possibly wrapped ring. -/
theorem remove_paths (room : len ≤ cap) (live : index < len) :
    (∀ i j, i ≤ index → j ≤ index →
      slot cap head (index-i) = slot cap head (index-j) → i = j) ∧
    (∀ i j, i < len-index → j < len-index →
      slot cap head (index+i) = slot cap head (index+j) → i = j) := by
  constructor <;> intro i j hi hj same
  · have eq := slot_injective (by omega) (by omega) same
    omega
  · have eq := slot_injective (by omega) (by omega) same
    omega

/-- Repacking after a prefix shift advances the head by one. Each surviving old
    item occupies precisely its new logical position, across either wrap. -/
theorem remove_order (valid : head < cap) (room : len ≤ cap)
    (survivor : j < len) (kept : j ≠ index) (prefixSide : Bool) :
    let newHead := if prefixSide then (if head+1 = cap then 0 else head+1) else head
    let newOffset := if j < index then j else j-1
    let moved := if prefixSide then (if j < index then j+1 else j)
                 else (if j < index then j else j-1)
    slot cap newHead newOffset = slot cap head moved := by
  cases prefixSide <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true]
  unfold slot
  repeat' split
  all_goals omega

/-- After the shift, insertion consumes its candidate and fills the final hole.
    On an occupied target the actual operation retains both inputs untouched. -/
theorem put_final (cells : Array (Option Value)) (pos : UInt64) (item : Value)
    (vacant : cells[pos.toNat]? = some none) :
    runOp policy #[some (.indexed count cells), some item] mem (.sput 0 (.lit pos) 1) =
      .ok ⟨true, #[some (.indexed (count+1) (cells.set! pos.toNat (some item))), none], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, vacant, bind, Except.bind, pure, Except.pure]

theorem put_occupied_retains (cells : Array (Option Value)) (pos : UInt64) (item previous : Value)
    (used : cells[pos.toNat]? = some (some previous)) :
    runOp policy #[some (.indexed count cells), some item] mem (.sput 0 (.lit pos) 1) =
      .ok ⟨false, #[some (.indexed count cells), some item], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, used, bind, Except.bind, pure, Except.pure]

/-- Insertion sends every old logical position at or after the index one place
    right. Before the index it keeps the old position. Either physical side
    may wrap while filling the initial endpoint hole. -/
theorem insert_order (valid : head < cap) (room : len < cap)
    (resident : j < len) (prefixSide : Bool) :
    let newHead := if prefixSide then (if head = 0 then cap-1 else head-1) else head
    let newOffset := if j < index then j else j+1
    let oldShifted := if prefixSide then
        (if j < index then (if head+j = 0 then cap-1 else head+j-1) else head+j)
      else (if j < index then head+j else head+j+1)
    slot cap newHead newOffset = (if oldShifted < cap then oldShifted else oldShifted-cap) := by
  cases prefixSide <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true] <;> unfold slot
  all_goals repeat' split
  all_goals omega

#print axioms put_final
#print axioms put_occupied_retains
#print axioms insert_order
#print axioms remove_order
#print axioms move_hole
#print axioms walk_prefix
#print axioms remove_paths
end Vive.Std.DequeShift
