-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations
import Vive.BitMask.PackProof

namespace Vive.Core.IndexedBuffer

theorem occupiedMask_bit (cells : Array (Option α)) (start : Nat) (i : Fin 64) :
    (occupiedMask cells start).toBitVec.getLsbD i.val = cells[start + i.val]?.join.isSome := by
  change (BitMask.wordOf cells Option.isSome start).toNat.testBit i.val = _
  rw [BitMask.wordOf_bit _ _ _ _ i.isLt]
  cases cells[start+i.val]? <;> rfl

/-- Counting the caller's slot as well as the buffer preserves each complete
    value, including the identities of any move-only fields. -/
theorem exchange_perm {cells : Array α} {i : Nat} {item old : α} {updated : Array α}
    (step : exchange cells i item = some (updated, old)) :
    (old :: updated.toList).Perm (item :: cells.toList) := by
  unfold exchange at step
  split at step
  next h =>
    cases step
    simpa using List.set_set_perm (as := item :: cells.toList) (i := 0) (j := i+1)
      (by simp) (by simpa using h)
  next => contradiction

theorem swap_perm {cells updated : Array α} (step : swap cells i j = some updated) :
    updated.Perm cells := by
  unfold swap at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases step
  apply Array.swap_perm

theorem insert_perm {cells updated : Array α} {cap i : Nat} {item : α}
    (step : insert cells cap i item = some updated) :
    updated.toList.Perm (item :: cells.toList) := by
  unfold insert at step
  split at step
  next =>
    cases step
    simpa using (List.perm_middle (a := item) (l₁ := cells.toList.take i) (l₂ := cells.toList.drop i))
  next => contradiction

theorem remove_perm {cells updated : Array α} {i : Nat} {old : α}
    (step : remove cells i = some (updated, old)) :
    (old :: updated.toList).Perm cells.toList := by
  unfold remove at step
  split at step
  next h =>
    cases step
    have hi : i < cells.toList.length := by simpa using h
    have original := List.take_append_drop i cells.toList
    rw [List.drop_eq_getElem_cons hi] at original
    have transfer := (List.perm_middle (a := cells.toList[i]) (l₁ := cells.toList.take i)
      (l₂ := cells.toList.drop (i + 1))).symm
    rw [original] at transfer
    simpa [List.eraseIdx_eq_take_drop_succ] using transfer
  next => contradiction

theorem reverseRange_perm {cells updated : Array α} {first count : Nat}
    (step : reverseRange cells first count = some updated) : updated.toList.Perm cells.toList := by
  unfold reverseRange at step
  split at step
  · cases step
    let tail := cells.toList.drop first
    have perm := ((List.reverse_perm (tail.take count)).append_left
      (cells.toList.take first)).append_right (tail.drop count)
    simpa [tail, List.append_assoc, -List.drop_drop] using perm
  · contradiction

theorem rotateOccupied_perm {cells moved : Array (Option α)} {first cut stop : Nat}
    (ok : rotateOccupied cells first cut stop = some moved) : moved.toList.Perm cells.toList := by
  dsimp only [rotateOccupied] at ok
  split at ok
  · cases ok
    let tail := cells.toList.drop first
    let region := tail.take (stop-first)
    have swapped := ((List.perm_append_comm (l₁ := region.drop (cut-first)) (l₂ := region.take (cut-first))).append_left
      (cells.toList.take first)).append_right (tail.drop (stop-first))
    simpa [region, tail, List.append_assoc, -List.drop_drop] using swapped
  · contradiction

private theorem moveRun_perm (order : List Nat) (first dest : Nat) (cells : Array α) :
    (order.foldl (fun live i => live.swapIfInBounds (first + i) (dest + i)) cells).Perm cells := by
  induction order generalizing cells with
  | nil => exact Array.Perm.refl _
  | cons offset rest ih =>
    apply (ih (cells.swapIfInBounds (first + offset) (dest + offset))).trans
    unfold Array.swapIfInBounds
    split
    · split
      · apply Array.swap_perm
      · exact Array.Perm.refl _
    · exact Array.Perm.refl _

/-- Includes vacancies and opaque residents. No original occurrence can be
    created or destroyed by a successful range transfer. -/
theorem moveWithin_perm {cells moved : Array (Option α)} {first stop dest : Nat}
    (ok : moveWithin cells first stop dest = some moved) : moved.Perm cells := by
  unfold moveWithin at ok
  split at ok
  · cases ok
    apply moveRun_perm
  · contradiction

end Vive.Core.IndexedBuffer
