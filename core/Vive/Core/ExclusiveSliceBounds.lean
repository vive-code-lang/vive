import Vive.Core.Reference.Primitive
import Vive.Memory.Spans
import Vive.Core.IndexedBuffer
import Vive.Core.Compaction
import Vive.Core.Reference.Operations
import Vive.Core.Span

namespace Vive.Core.ExclusiveSlices
open Vive.Memory Reference

/-- The word subtraction in the split wrapper yields the two spans of the
    checked heap model, including a cut at either endpoint. -/
theorem split_spans (root : Nat) {cut size : UInt64} (valid : cut ≤ size) :
    (⟨root,0,size.toNat⟩ : Span).split? cut.toNat =
      some (⟨root,0,cut.toNat⟩,⟨root,cut.toNat,(size-cut).toNat⟩) := by
  have within := UInt64.le_iff_toNat_le.mp valid
  simp [Span.split?,within,UInt64.toNat_sub_of_le size cut valid]

/-- Splitting a live child uses a cut relative to its own start. Even the
    boundary of an empty suffix is an exact word address within the root. -/
theorem split_child_spans (root : Nat) {first count cut size : UInt64}
    (parent : first.toNat + count.toNat ≤ size.toNat) (valid : cut ≤ count) :
    (⟨root,first.toNat,count.toNat⟩ : Span).split? cut.toNat =
      some (⟨root,first.toNat,cut.toNat⟩,⟨root,(first+cut).toNat,(count-cut).toNat⟩) := by
  have inside := UInt64.le_iff_toNat_le.mp valid
  have bounded := UInt64.toNat_lt size
  have boundary : (first+cut).toNat = first.toNat+cut.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp [Span.split?, inside, boundary, UInt64.toNat_sub_of_le count cut valid]

/-- The scalar addition in a child exchange computes its backing index
    exactly, even when the backing length is the largest word. -/
theorem translated_index {first count i size : UInt64}
    (span : first.toNat + count.toNat ≤ size.toNat) (localIndex : i < count) :
    (first+i).toNat = first.toNat+i.toNat ∧ (first+i).toNat < size.toNat := by
  have inside := UInt64.lt_iff_toNat_lt.mp localIndex
  have bounded := UInt64.toNat_lt size
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A word inside a validated relative span is a valid absolute index, even
    when the subtraction used to test membership wraps. -/
theorem relative_index_lt {first count index size : UInt64} (start : first ≤ size)
    (fits : count ≤ size-first) (member : index-first < count) : index < size := by
  have span := (Vive.Core.Span.guard_agrees first count size).mp ⟨start,fits⟩
  have bound := (translated_index span member).2
  rw [UInt64.add_comm first (index-first), UInt64.sub_add_cancel] at bound
  exact UInt64.lt_iff_toNat_lt.mpr bound

/-- Either ordering of accepted sibling indices names distinct resident cells. -/
theorem sibling_indices {cut size i j : UInt64} (valid : cut ≤ size)
    (left : i < cut) (right : j < size-cut) :
    i.toNat < (cut+j).toNat ∧ (cut+j).toNat < size.toNat := by
  have fits := UInt64.le_iff_toNat_le.mp valid
  have room : cut.toNat + (size-cut).toNat ≤ size.toNat := by
    rw [UInt64.toNat_sub_of_le size cut valid]
    omega
  obtain ⟨exactIndex,bound⟩ := translated_index room right
  have below := UInt64.lt_iff_toNat_lt.mp left
  omega

/-- With the span and local guards supplied by the lowering, the actual
    Reference buffer operation returns the resident, updates that one cell,
    and leaves the complete machine memory unchanged. -/
theorem exchange_resident {first count i size : UInt64}
    (span : first.toNat + count.toNat ≤ size.toNat) (localIndex : i < count)
    (root : liveAt slots buf = .ok (.buffer cap cells)) (length : cells.size = size.toNat)
    (incoming : liveAt slots elem = .ok item) :
    let pos := first.toNat + i.toNat
    have inBounds : pos < cells.size := by
      have := UInt64.lt_iff_toNat_lt.mp localIndex
      dsimp [pos]; omega
    runOp policy slots mem (.exchange buf (.lit (first+i)) elem) =
      .ok ⟨true, (slots.set! buf (some (.buffer cap (cells.set pos item)))).set! elem cells[pos], mem⟩ := by
  obtain ⟨exactIndex,bound⟩ := translated_index span localIndex
  dsimp only
  rw [exchange_buffer_at root (show readArg slots (.lit (first+i)) = .ok (first+i) from rfl) incoming]
  simp [IndexedBuffer.exchange,exactIndex,show first.toNat+i.toNat < cells.size by omega]

/-- Swapping two valid child offsets permutes the original residents. A cell
    outside the child keeps its original value, including in a sibling. -/
theorem swap_child_residents {first count i j size : UInt64} {cells : Array α}
    (span : first.toNat + count.toNat ≤ size.toNat) (left : i < count) (right : j < count)
    (length : cells.size = size.toNat) :
    ∃ updated, IndexedBuffer.swap cells (first+i).toNat (first+j).toNat = some updated ∧
      updated.Perm cells ∧ ∀ k, k < first.toNat ∨ first.toNat + count.toNat ≤ k →
        updated[k]? = cells[k]? := by
  obtain ⟨ei, hi⟩ := translated_index span left
  obtain ⟨ej, hj⟩ := translated_index span right
  have a : (first+i).toNat < cells.size := length ▸ hi
  have b : (first+j).toNat < cells.size := length ▸ hj
  let updated := cells.swap _ _ a b
  have step : IndexedBuffer.swap cells (first+i).toNat (first+j).toNat = some updated := by
    simp only [IndexedBuffer.swap, dif_pos a, dif_pos b, updated]
  refine ⟨updated, step, IndexedBuffer.swap_perm step, ?_⟩
  intro k exterior
  have ilt := UInt64.lt_iff_toNat_lt.mp left
  have jlt := UInt64.lt_iff_toNat_lt.mp right
  have ni : k ≠ (first+i).toNat := by omega
  have nj : k ≠ (first+j).toNat := by omega
  simp only [updated, Array.getElem?_swap, if_neg (Ne.symm nj), if_neg (Ne.symm ni)]

/-- The checked reference swap updates only the owning buffer. The two
    translated positions remain in the child and other residents keep their values. -/
theorem swap_child_at {first count i j size : UInt64}
    (span : first.toNat + count.toNat ≤ size.toNat) (left : i < count) (right : j < count)
    (root : liveAt slots buf = .ok (.buffer cap cells)) (length : cells.size = size.toNat) :
    ∃ updated, runOp policy slots mem (.swap buf (.lit (first+i)) (.lit (first+j))) =
      .ok ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩ ∧ updated.Perm cells ∧
      ∀ k, k < first.toNat ∨ first.toNat + count.toNat ≤ k → updated[k]? = cells[k]? := by
  obtain ⟨updated, step, perm, outside⟩ := swap_child_residents span left right length
  refine ⟨updated, ?_, perm, outside⟩
  rw [swap_buffer_at root (show readArg slots (.lit (first+i)) = .ok (first+i) from rfl)
        (show readArg slots (.lit (first+j)) = .ok (first+j) from rfl), step]

/-- After either exit from a resident edit, keeping the returned value closes
    the cursor immediately, restoring both neighboring regions in order. -/
theorem edit_child_resident (cells : Array α) (before after : List α) (old updated : α)
    (split : cells.toList = before ++ old :: after) :
    (do let (original, cursor) ← (Compaction.startAt cells before.length).next
        let kept ← cursor.keep updated
        return (original, ← kept.close)) = some (old, (before ++ updated :: after).toArray) := by
  rw [Compaction.startAt_next_split cells before after old split]
  simp [Compaction.keep, Compaction.close, Compaction.finish, Compaction.contents, List.append_assoc]

/-- A live read in the other child sees the original value after an edit,
    including when the callback reports ordinary refusal after writing. -/
theorem read_outside_edit (cells : Array α) (before after : List α) (old updated : α)
    (split : cells.toList = before ++ old :: after) (outside : i ≠ before.length) :
    (do let (original, cursor) ← (Compaction.startAt cells before.length).next
        let kept ← cursor.keep updated
        return (original, ← kept.close)).map (fun (r : α × Array α) => r.2[i]?) = some cells[i]? := by
  rw [edit_child_resident cells before after old updated split]
  apply congrArg some
  change (before ++ updated :: after).toArray[i]? = cells[i]?
  calc
    _ = (before ++ updated :: after)[i]? := List.getElem?_toArray
    _ = (before ++ old :: after)[i]? := by
      by_cases left : i < before.length
      · simp [List.getElem?_append_left left]
      · have right : before.length ≤ i := Nat.le_of_not_lt left
        rw [List.getElem?_append_right right, List.getElem?_append_right right]
        cases h : i - before.length with
        | zero => omega
        | succ n => rfl
    _ = cells[i]? := by rw [← split]; exact Array.getElem?_toList

/-- Taking an occupied slot leaves the restoring put enabled. For any item
    returned by the handler, the two storage updates in Reference have exactly
    the effect of replacing that resident, including the live count. -/
theorem edit_slot_resident (cells : Array (Option α)) (count i : Nat) (old updated : α)
    (present : cells[i]? = some (some old)) (nonempty : 0 < count) :
    (cells.set! i none)[i]? = some none ∧
      ((count - 1) + 1, (cells.set! i none).set! i (some updated)) =
        (count, cells.set! i (some updated)) := by
  have inside : i < cells.size := by
    exact (Array.getElem?_eq_some_iff.mp present).1
  simp [Array.set!_eq_setIfInBounds, inside, Nat.sub_add_cancel nonempty]

/-- Reversing the exact middle child keeps both exterior lists in place. -/
theorem reverse_child_residents (before middle after : List α) :
    IndexedBuffer.reverseRange (before ++ middle ++ after).toArray before.length middle.length =
      some ((before ++ middle.reverse ++ after).toArray) := by
  have fits : before.length + middle.length ≤ (before ++ middle ++ after).toArray.size := by simp
  simp [IndexedBuffer.reverseRange, fits, List.append_assoc, List.take_left, List.drop_left]

end Vive.Core.ExclusiveSlices
