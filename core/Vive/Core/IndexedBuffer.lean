-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations
import Vive.BitMask.PackProof

/-! Index and resident guarantees for the operations on reference buffers. -/
namespace Vive.Core.IndexedBuffer

theorem findIndex?_eq (used : Nat → Bool) (reverse : Bool) (start count : Nat) :
    findIndex? used reverse start count =
      (if reverse then (List.range' start count).reverse else List.range' start count).find? used := by
  induction count generalizing start with
  | zero => cases reverse <;> rfl
  | succ n ih =>
    cases reverse
    · cases h : used start <;> simp [findIndex?,List.range'_succ,ih,h]
    · cases h : used (start+n) <;> simp [findIndex?,List.range'_concat,ih,h]

theorem findOccupied_spec (cells : Array (Option α)) (start limit : Nat) :
    let i := findOccupied cells start limit
    (i = limit ∨ (start ≤ i ∧ i < min limit cells.size ∧ cells[i]?.join.isSome)) ∧
    ∀ j, start ≤ j → j < min i cells.size → cells[j]?.join.isSome = false := by
  simp only [findOccupied,findIndex?_eq,Bool.false_eq_true,↓reduceIte]
  cases found : (List.range' start (min limit cells.size - start)).find? (fun k => cells[k]?.join.isSome) with
  | none =>
    simp only [Option.getD_none]
    have gap := List.find?_range'_eq_none.mp found
    exact ⟨Or.inl trivial, fun j lo hi => by simpa using gap j lo (by omega)⟩
  | some i =>
    simp only [Option.getD_some]
    obtain ⟨used,inside,gap⟩ := List.find?_range'_eq_some.mp found
    rw [List.mem_range'_1] at inside
    exact ⟨Or.inr ⟨inside.1,by omega,used⟩, fun j lo hi => by simpa using gap j lo (by omega)⟩

theorem occupiedMask_bit (cells : Array (Option α)) (start : Nat) (i : Fin 64) :
    (occupiedMask cells start).toBitVec.getLsbD i.val = cells[start + i.val]?.join.isSome := by
  change (BitMask.wordOf cells Option.isSome start).toNat.testBit i.val = _
  rw [BitMask.wordOf_bit _ _ _ _ i.isLt]
  cases cells[start+i.val]? <;> rfl

theorem extend_old (cells : Array α) (empty : α) (h : i < cells.size) :
    (extend cells n empty)[i]? = cells[i]? := by
  simp [extend, Array.getElem?_append, h]

theorem extend_new (cells : Array α) (empty : α) (lo : cells.size ≤ i) (hi : i < n) :
    (extend cells n empty)[i]? = some empty := by
  simp [extend, Array.getElem?_append, Nat.not_lt_of_le lo, Array.getElem?_replicate, (show i - cells.size < n - cells.size by omega)]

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
  · rename_i h
    cases step
    simpa using List.perm_insertIdx item cells.toList (by simpa using h.1)
  · contradiction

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

private theorem splice_perm (cells items : Array α) (ordered : first ≤ stop) (fits : stop ≤ cells.size)
    (p : items.toList.Perm (cells.extract first stop).toList) :
    (splice cells first stop items).toList.Perm cells.toList := by
  have same : splice cells first stop (cells.extract first stop) = cells := by
    simp [splice, Array.take, Array.drop, Array.extract_append_extract, Nat.max_eq_right ordered,Nat.max_eq_right fits]
  conv => rhs; rw [←same]
  simpa only [splice,Array.toList_append] using
    (p.append_left (cells.take first).toList).append_right (cells.drop stop).toList

/-- A bounded reversal keeps its prefix and suffix in order. -/
theorem reverseRange_ok {cells : Array α} (fits : first + count ≤ cells.size) :
    reverseRange cells first count =
      some (cells.toList.take first ++ ((cells.toList.drop first).take count).reverse ++
        (cells.toList.drop first).drop count).toArray := by
  simp only [reverseRange,if_pos fits,Option.some.injEq]
  apply Array.toList_inj.mp
  simp [splice,Array.take,Array.drop,List.extract,Nat.add_sub_cancel_left,List.take_of_length_le]

theorem reverseRange_perm {cells updated : Array α} {first count : Nat}
    (step : reverseRange cells first count = some updated) : updated.toList.Perm cells.toList := by
  dsimp only [reverseRange] at step
  split at step
  · rename_i fits
    cases step
    apply splice_perm _ _ (by omega) fits
    simp
  · contradiction

theorem rotateOccupied_perm {cells moved : Array (Option α)} {first cut stop : Nat}
    (ok : rotateOccupied cells first cut stop = some moved) : moved.toList.Perm cells.toList := by
  dsimp only [rotateOccupied] at ok
  split at ok
  · rename_i fits
    cases ok
    apply splice_perm _ _ (by omega) fits.2.2.1
    have joined : cells.extract first cut ++ cells.extract cut stop = cells.extract first stop := by
      simp [Array.extract_append_extract, Nat.min_eq_left fits.1, Nat.max_eq_right fits.2.1]
    rw [← joined, Array.toList_append, Array.toList_append]
    exact List.perm_append_comm
  · contradiction

/-- A live source and vacant newly covered cells guarantee the transfer succeeds. -/
theorem moveWithin_admitted {cells : Array (Option α)} {first stop dest : Nat}
    (bounds : first ≤ stop ∧ stop ≤ cells.size ∧ dest ≤ cells.size ∧ stop - first ≤ cells.size - dest)
    (source : ∀ i, i < stop - first → cells[first + i]!.isSome = true)
    (space : ∀ i, i < stop - first →
      (first ≤ dest + i ∧ dest + i < stop) ∨ cells[dest + i]!.isNone = true) :
    (moveWithin cells first stop dest).isSome = true := by
  have admitted : admitsMove cells first stop dest = true := by
    simp only [admitsMove,if_pos bounds,Bool.and_eq_true]
    constructor
    · rw [Array.all_iff_forall]
      intro i hi inside
      simpa [Nat.add_sub_of_le inside.1,getElem!_pos cells i hi] using source (i-first) (by omega)
    · split <;> rw [Array.all_iff_forall] <;> intro i hi inside
      all_goals
        have h := space (i-dest) (by omega)
        rw [Nat.add_sub_of_le (show dest ≤ i by omega),getElem!_pos cells i hi] at h
        exact h.resolve_left (by omega)
  simp [moveWithin,admitted]

private theorem swapIfInBounds_perm (xs : Array α) (i j : Nat) : (xs.swapIfInBounds i j).Perm xs := by
  unfold Array.swapIfInBounds
  split
  · split
    · exact Array.swap_perm ..
    · exact Array.Perm.refl _
  · exact Array.Perm.refl _

theorem Move.walk_perm (back : Bool) (first dest n : Nat) (cells : Array α) :
    (Move.walk back first dest n cells).Perm cells := by
  induction n generalizing cells first dest with
  | zero => exact .refl _
  | succ n ih =>
    rw [Move.walk]
    split <;> exact (ih _ _ _).trans (swapIfInBounds_perm ..)

/-- Includes vacancies and opaque residents. No original occurrence can be
    created or destroyed by a successful range transfer. -/
theorem moveWithin_perm {cells moved : Array (Option α)} {first stop dest : Nat}
    (ok : moveWithin cells first stop dest = some moved) : moved.Perm cells := by
  unfold moveWithin at ok
  split at ok
  · cases ok
    apply Move.walk_perm
  · contradiction

theorem equalSlices_eq (x y : Subarray α) (eqv : α → α → Bool) :
    equalSlices x y eqv = (materialize x).isEqv (materialize y) eqv := by
  have size (s : Subarray α) : (materialize s).size = s.size := by
    simp [materialize, Subarray.size, Nat.min_eq_left s.stop_le_array_size]
  have loop (same : x.size = y.size) (n : Nat) (h : n ≤ x.size) :
      equalSlices.go x y eqv same n h = Array.isEqvAux (materialize x)
        (materialize y) (by simpa [size]) eqv n (by simpa [size]) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [equalSlices.go, Array.isEqvAux, ih]
      simp only [materialize, Array.getElem_extract]
      rfl
  unfold equalSlices Array.isEqv
  by_cases same : x.size = y.size
  · simp only [dif_pos same, loop, size]
  · simp [size, same]

end Vive.Core.IndexedBuffer
