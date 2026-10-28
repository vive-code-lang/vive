import Vive.Values.Reference.Operations

namespace SparseRemoval
open Vive.Values Vive.Values.Reference

theorem preflight (table : readIndexed slots arr = .ok (n, cells))
    (index : readArg slots atIndex = .ok i) :
    runOp policy slots mem (.shas arr atIndex) = .ok ⟨cells[i.toNat]?.join.isSome, slots, mem⟩ := by
  simp [runOp, table, index, bind, Except.bind, pure, Except.pure]

theorem take_missing (table : readIndexed slots arr = .ok (n, cells))
    (index : readArg slots atIndex = .ok i) (missing : cells[i.toNat]?.join = none) :
    runOp policy slots mem (.stake arr atIndex result) = .ok ⟨false, slots, mem⟩ := by
  change cells[i.toNat]?.bind id = none at missing
  simp [runOp, table, index, missing, bind, Except.bind, pure, Except.pure]

theorem take_present (table : readIndexed slots arr = .ok (n, cells))
    (index : readArg slots atIndex = .ok i) (present : cells[i.toNat]?.join = some value) :
    runOp policy slots mem (.stake arr atIndex result) = .ok ⟨true,
      (slots.set! arr (some (.indexed (n-1) (cells.set! i.toNat none)))).set! result (some value), mem⟩ := by
  change cells[i.toNat]?.bind id = some value at present
  simp [runOp, table, index, present, bind, Except.bind, pure, Except.pure]

theorem after_take {cells : Array (Option α)} (removed : cells[i]? = some (some taken))
    (endpoint : cells[j]? = some (some resident)) :
    (cells.set! i none)[i]? = some none ∧
      (cells.set! i none)[j]?.join = if i = j then none else some resident := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp removed
  constructor
  · simp [hi]
  · by_cases same : i = j
    · subst j; simp [hi]
    · simp [Array.getElem?_setIfInBounds, same, endpoint]

theorem move_distinct {cells : Array (Option Value)} {i j : UInt64} (removed : cells[i.toNat]? = some (some taken))
    (endpoint : cells[j.toNat]? = some (some resident)) (different : i.toNat ≠ j.toNat)
    (table : readIndexed slots arr = .ok (n, cells.set! i.toNat none))
    (sourceRead : readArg slots fromIndex = .ok j) (dest : readArg slots toIndex = .ok i) :
    runOp policy slots mem (.smove arr fromIndex arr toIndex) = .ok ⟨true, slots.set! arr (some
      (.indexed n (((cells.set! i.toNat none).set! j.toNat none).set! i.toNat (some resident)))), mem⟩ := by
  obtain ⟨vacant, preserved⟩ := after_take removed endpoint
  rw [if_neg different] at preserved
  change (cells.setIfInBounds i.toNat none)[i.toNat]? = some none at vacant
  change (cells.setIfInBounds i.toNat none)[j.toNat]?.bind id = some resident at preserved
  simp [runOp, table, sourceRead, dest, vacant, preserved, bind, Except.bind, pure, Except.pure]

theorem move_same {cells : Array (Option Value)} {i : UInt64} (removed : cells[i.toNat]? = some (some taken))
    (table : readIndexed slots arr = .ok (n, cells.set! i.toNat none))
    (sourceRead : readArg slots fromIndex = .ok i) (dest : readArg slots toIndex = .ok i) :
    runOp policy slots mem (.smove arr fromIndex arr toIndex) = .ok ⟨false, slots, mem⟩ := by
  obtain ⟨vacant, _⟩ := after_take removed removed
  change (cells.setIfInBounds i.toNat none)[i.toNat]? = some none at vacant
  have absent : (cells.setIfInBounds i.toNat none)[i.toNat]?.bind id = none := by rw [vacant]; rfl
  simp [runOp, table, sourceRead, dest, vacant, absent, bind, Except.bind, pure, Except.pure]

/-- After moving the second resident into the first vacancy, its old cell is vacant. -/
theorem swap_refill_vacancy {cells : Array (Option α)} (right : j < cells.size) (different : i ≠ j) :
    (((cells.set! i none).set! j none).set! i (some resident))[j]? = some none := by
  simp [Array.getElem?_setIfInBounds, right, different]

/-- A put into either proved vacancy consumes the held original and keeps allocation history. -/
theorem put_original (table : readIndexed slots arr = .ok (n, cells))
    (index : readArg slots atIndex = .ok i) (vacant : cells[i.toNat]? = some none)
    (original : liveAt slots held = .ok value) :
    runOp policy slots mem (.sput arr atIndex held) = .ok ⟨true,
      (slots.set! held none).set! arr (some (.indexed (n+1) (cells.set! i.toNat (some value)))), mem⟩ := by
  simp [runOp, table, index, vacant, original, bind, Except.bind, pure, Except.pure]

/-- The four cell updates of take, move and refill exchange only the two original residents. -/
theorem swapped_cells {cells : Array (Option α)} (left : i < cells.size) (right : j < cells.size)
    (different : i ≠ j) (a b : α) :
    let result := (((cells.set! i none).set! j none).set! i (some b)).set! j (some a)
    result[i]? = some (some b) ∧ result[j]? = some (some a) ∧
      ∀ k, k ≠ i → k ≠ j → result[k]? = cells[k]? := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Array.getElem?_setIfInBounds, left, Ne.symm different]
  · simp [Array.getElem?_setIfInBounds, right]
  · intro k ki kj
    simp [Array.getElem?_setIfInBounds, Ne.symm ki, Ne.symm kj]

#print axioms swap_refill_vacancy
#print axioms put_original
#print axioms swapped_cells
#print axioms preflight
#print axioms take_missing
#print axioms take_present
#print axioms after_take
#print axioms move_distinct
#print axioms move_same
end SparseRemoval
