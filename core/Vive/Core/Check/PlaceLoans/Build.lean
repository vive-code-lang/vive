-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceLoans.Counts
import Vive.Core.Check.Flow.Transfer
import Vive.Core.IR.Traversal

/-! A freshly scanned frame and an incremental edit to a previously
    indexed frame agree on the multiplicity of each root, home and subtree. -/
namespace Vive.Core.Check.PlaceLoans
open Flow (touches changed Outside refreshAll)

private theorem changeSlot_eq :
    changeSlot loans places slots i value inserting = changeMany loans places slots[i]! value.parents inserting := by
  cases value <;> try rfl
  rename_i roots; cases roots <;> rfl

theorem ofState_indexed (places : Option Places) (slots : Array Slot) (state : Array SlotState) :
    Indexed (ofState places slots state) places slots state := by
  let visit := fun (loans : PlaceLoans) (value,i) => loans.changeSlot places slots i value true
  have scanned (n : Nat) (bound : n ≤ state.size) :
      Counts places ((state.toList.take n).zipIdx.foldl visit {}) slots n (state[·]!) := by
    induction n with
    | zero => exact Counts.empty
    | succ n ih =>
      have live : n < state.toList.length := by simpa using bound
      rw [List.take_succ_eq_append_getElem live,List.zipIdx_append,List.foldl_append]
      simpa [visit,Nat.min_eq_left (Nat.le_of_lt live),changeSlot_eq,getElem!_pos state n (by omega)]
        using (ih (by omega)).add
  simpa [Indexed,ofState,Analysis.Indexed.foldlArray,Analysis.Indexed.foldlArrayM,visit,←List.foldl_eq_foldlM]
    using scanned _ (Nat.le_refl _)

private theorem writes_mem (single : refreshAll op = false) : i ∈ writes op ↔ touches op i := by
  rw [touches,single,Bool.false_or]
  apply Operation.foldOperands_rel op (fun (xs : List Nat) (seen : Bool) => i ∈ xs ↔ seen)
  · simp
  · intro role k xs seen ok
    cases role <;> simp only [changed,↓reduceIte,List.mem_cons,Bool.false_and,Bool.true_and,Bool.or_false,Bool.or_eq_true,beq_iff_eq]
    all_goals first | exact ok | rw [show (i ∈ xs ↔ seen = true) from ok, @eq_comm _ i k,or_comm]
  · exact fun _ _ _ h => h

private def mixed (old next : Contents) (done : Std.HashSet Nat) (i : Nat) :=
  if done.contains i then next i else old i

private theorem mixed_here (old next : Contents) (done : Std.HashSet Nat) (i : Nat) : mixed old next (done.insert i) i = next i := by
  simp [mixed]

private theorem mixed_else (ne : j ≠ i) : mixed old next (done.insert i) j = mixed old next done j := by
  simp [mixed,Ne.symm ne]

private theorem applyOne_same (h : mixed old next st.seen i = next i) : applyOne places slots old next st i = st := by
  unfold applyOne
  have ok : old i = next i ∨ st.seen.contains i := by
    unfold mixed at h
    split at h <;> first | exact .inr (by assumption) | exact .inl h
  simp only [Bool.or_eq_true,beq_iff_eq,ok,if_true]

private theorem applyOne_new (h : mixed old next st.seen i ≠ next i) :
    applyOne places slots old next st i = ⟨st.seen.insert i,
      changeMany (changeMany st.loans places slots[i]! (mixed old next st.seen i).parents false)
        places slots[i]! (next i).parents true⟩ := by
  unfold mixed at h
  split at h <;> try contradiction
  rename_i absent
  simp [applyOne,mixed,absent,h,replaceParents,changeSlot_eq]

private theorem complete (xs : List Nat) (st : Edits) (old next : Contents)
    (before : Counts places st.loans slots n (mixed old next st.seen))
    (remaining : ∀ j, mixed old next st.seen j ≠ next j → j < n ∧ j ∈ xs) :
    Counts places (xs.foldl (applyOne places slots old next) st).loans slots n next := by
  induction xs generalizing st with
  | nil =>
    exact before.congr (fun i _ => by
      apply Classical.byContradiction; intro h
      have bad := (remaining i h).2
      contradiction)
  | cons i xs ih =>
    rw [List.foldl_cons]
    by_cases no : mixed old next st.seen i = next i
    · rw [applyOne_same no]
      refine ih st before fun j diff => ?_
      obtain ⟨hi,more⟩ := remaining j diff
      exact ⟨hi,(List.mem_cons.mp more).resolve_left (fun eq => diff (eq ▸ no))⟩
    rw [applyOne_new no]
    refine ih _ ?_ fun j diff => ?_
    · have updated := before.replace (places:=places) (next:=mixed old next (st.seen.insert i))
        (remaining i no).1 fun _ _ ne => (mixed_else ne).symm
      simpa only [mixed_here] using updated
    have ne : j ≠ i := fun eq => diff (eq ▸ mixed_here _ _ _ _)
    have prem : mixed old next st.seen j ≠ next j := by simpa only [mixed_else ne] using diff
    obtain ⟨hi,more⟩ := remaining j prem
    exact ⟨hi,(List.mem_cons.mp more).resolve_left ne⟩

theorem Indexed.after (h : Indexed loans places slots old) (size : next.size = old.size) (changes : Outside op old next) :
    Indexed (loans.after places slots old next op) places slots next := by
  cases single : refreshAll op with
  | true =>
    change Indexed (if refreshAll op then ofState _ _ _ else _) _ _ _
    rw [if_pos single]
    exact ofState_indexed _ _ _
  | false =>
    have applied : loans.after places slots old next op =
        ((writes op).foldl (applyOne places slots (old[·]!) (next[·]!)) ⟨{}, loans⟩).loans := by
      rw [PlaceLoans.after, if_neg (by simp [single])]
      cases writes op with
      | nil => rfl
      | cons i rest => cases rest <;> rfl
    rw [applied]
    unfold Indexed
    rw [size]
    apply complete
    · exact h.congr fun i _ => by simp [mixed]
    intro i moved
    have neq : old[i]! ≠ next[i]! := by simpa [mixed] using moved
    refine ⟨?_,(writes_mem single).mpr (by apply Classical.byContradiction; intro no; exact neq (changes i no))⟩
    apply Classical.byContradiction; intro bad
    exact neq (by simp [getElem!_def,getElem?_neg old i bad,getElem?_neg next i (by omega)])

end Vive.Core.Check.PlaceLoans
