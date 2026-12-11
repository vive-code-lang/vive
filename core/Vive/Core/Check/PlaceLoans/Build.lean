-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceLoans.Counts
import Vive.Core.Check.Flow.Transfer
import Vive.Core.IR.Traversal

/-! A freshly scanned frame and an incremental edit to a previously
    indexed frame produce exactly the same two parent counts. -/
namespace Vive.Core.Check.PlaceLoans
open Flow (touches changed Outside refreshAll)

private def add (places : Option Places) (slots : Array Slot) (read : Contents) (loans : PlaceLoans) (i : Nat) :=
  changeMany loans places slots[i]! (read i).parents true

private theorem scanned (places : Option Places) (slots : Array Slot) (state : Array SlotState) :
    ofState places slots state = (List.range state.size).foldl (add places slots (state[·]!)) {} := by
  let f := add places slots (state[·]!)
  simp [-List.forIn'_yield_eq_foldl,ofState,Std.Range.forIn'_eq_forIn'_range',Id.run]
  apply Eq.trans (b := forIn' (m := Id) (List.range state.size) {} (fun i _ prev => ForInStep.yield (f prev i)))
  · apply List.forIn'_congr List.range_eq_range'.symm rfl
    intro i hi prev
    unfold f add changeMany
    dsimp only
    rw [getElem!_pos state i (List.mem_range.mp hi)]
    cases state[i]'(List.mem_range.mp hi) <;> rfl
  · rw [List.forIn'_yield_eq_foldl,List.foldl_attach (f:=f)]

private theorem range_counts (places : Option Places) (slots : Array Slot) (read : Contents) (n : Nat) :
    Counts places ((List.range n).foldl (add places slots read) {}) slots n read := by
  induction n with
  | zero => exact Counts.empty
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]
    exact ih.add

theorem ofState_indexed (places : Option Places) (slots : Array Slot) (state : Array SlotState) :
    Indexed (ofState places slots state) places slots state := by
  rw [scanned]
  exact range_counts _ _ _ _

private abbrev Pair := MProd (Std.HashSet Nat) PlaceLoans

private def applyOne (places : Option Places) (slots : Array Slot) (old next : Contents) (state : Pair) (i : Nat) : Pair :=
  if old i == next i || state.fst.contains i then state else
  ⟨state.fst.insert i,
    changeMany (changeMany state.snd places slots[i]! (old i).parents false) places slots[i]! (next i).parents true⟩

private theorem applied (loans : PlaceLoans) (op : Op) (notAll : refreshAll op = false) :
    loans.after places slots old next op =
      ((writes op).foldl (applyOne places slots (old[·]!) (next[·]!)) ⟨{},loans⟩).snd := by
  unfold after
  change (if refreshAll op then _ else _) = _
  simp only [notAll,Bool.false_eq_true,if_false]
  simp [Id.run]
  let f := applyOne places slots (old[·]!) (next[·]!)
  apply congrArg MProd.snd
  apply Eq.trans (b:=forIn (m:=Id) (writes op) ⟨{},loans⟩ (fun i r => ForInStep.yield (f r i)))
  · congr 1
    funext i r
    simp only [f,applyOne,changeMany,Bool.or_eq_true,beq_iff_eq]
    by_cases same : old[i]! = next[i]! <;> by_cases done : r.fst.contains i <;> simp [same,done,replaceParents,Id.run]
  · rw [List.forIn_yield_eq_foldl]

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

private theorem applyOne_same (h : mixed old next st.fst i = next i) : applyOne places slots old next st i = st := by
  unfold applyOne
  have ok : old i = next i ∨ st.fst.contains i := by
    unfold mixed at h
    split at h <;> first | exact .inr (by assumption) | exact .inl h
  simp only [Bool.or_eq_true,beq_iff_eq,ok,if_true]

private theorem applyOne_new (h : mixed old next st.fst i ≠ next i) :
    applyOne places slots old next st i = ⟨st.fst.insert i,
      changeMany (changeMany st.snd places slots[i]! (mixed old next st.fst i).parents false)
        places slots[i]! (next i).parents true⟩ := by
  unfold mixed at h
  split at h <;> try contradiction
  rename_i absent
  simp [applyOne,mixed,absent,h]

private theorem complete (xs : List Nat) (st : Pair) (old next : Contents)
    (before : Counts places st.snd slots n (mixed old next st.fst))
    (remaining : ∀ j, mixed old next st.fst j ≠ next j → j < n ∧ j ∈ xs) :
    Counts places (xs.foldl (applyOne places slots old next) st).snd slots n next := by
  induction xs generalizing st with
  | nil =>
    exact before.congr (fun i _ => by
      apply Classical.byContradiction; intro h
      have bad := (remaining i h).2
      contradiction)
  | cons i xs ih =>
    rw [List.foldl_cons]
    by_cases no : mixed old next st.fst i = next i
    · rw [applyOne_same no]
      refine ih st before fun j diff => ?_
      obtain ⟨hi,more⟩ := remaining j diff
      exact ⟨hi,(List.mem_cons.mp more).resolve_left (fun eq => diff (eq ▸ no))⟩
    rw [applyOne_new no]
    refine ih _ ?_ fun j diff => ?_
    · have updated := before.replace (places:=places) (next:=mixed old next (st.fst.insert i))
        (remaining i no).1 fun _ _ ne => (mixed_else ne).symm
      simpa only [mixed_here] using updated
    have ne : j ≠ i := fun eq => diff (eq ▸ mixed_here _ _ _ _)
    have prem : mixed old next st.fst j ≠ next j := by simpa only [mixed_else ne] using diff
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
    rw [applied loans op single]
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
