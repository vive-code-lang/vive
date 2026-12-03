-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join
import Vive.Core.Typing.Contexts

/-! A production merge of two arrival frames. The raw merge has a
    decreasing rank whenever it revises a slot. -/

namespace Vive.Core.Check

open Typing
open Analysis (Domain)

private theorem ordered_unique {xs ys : List Nat} (a : xs.Pairwise (· ≤ ·)) (b : ys.Pairwise (· ≤ ·))
    (left : xs.Nodup) (right : ys.Nodup) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := (same y).mpr List.mem_cons_self; contradiction
  | cons x xs ih =>
    cases ys with
    | nil => have := (same x).mp List.mem_cons_self; contradiction
    | cons y ys =>
      obtain ⟨leastA, ax⟩ := List.pairwise_cons.mp a
      obtain ⟨leastB, bys⟩ := List.pairwise_cons.mp b
      obtain ⟨freshA, dx⟩ := List.nodup_cons.mp left
      obtain ⟨freshB, dy⟩ := List.nodup_cons.mp right
      have xy := List.mem_cons.mp ((same x).mp List.mem_cons_self)
      have yx := List.mem_cons.mp ((same y).mpr List.mem_cons_self)
      have eq : x = y := by
        rcases xy with eq | h
        · exact eq
        rcases yx with eq | k
        · exact eq.symm
        exact Nat.le_antisymm (leastA _ k) (leastB _ h)
      subst y
      congr 1
      apply ih ax bys dx dy
      intro i
      by_cases e : i = x
      · simp [e, freshA, freshB]
      simpa [e] using same i

private def indexed (n : Nat) (ps : List Nat) :=
  ((Std.HashSet.ofList ps).toList.filter (· < n)).mergeSort

private theorem indexed_eq (n : Nat) (ps : List Nat) :
    indexed n ps = (List.range n).filter ps.contains := by
  unfold indexed
  let set := Std.HashSet.ofList ps
  have distinct : set.toList.Nodup := by
    simpa only [List.Nodup, beq_eq_false_iff_ne] using set.distinct_toList
  refine ordered_unique ?_ ((List.pairwise_le_range).filter _) ?_
    (List.filter_sublist.nodup List.nodup_range) ?_
  · simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) (set.toList.filter (· < n))
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup distinct)
  · intro i
    simp [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, Std.HashSet.contains_ofList, and_comm]

private theorem joinReads_shape (a b : SlotState) (n : Nat) :
    a.joinReads? b n = if reader a && reader b then
      match (List.range n).filter (a.parents ++ b.parents).contains with
      | [] => none
      | p :: rest => some (.fromOrigins p rest)
    else none := by
  change (if reader a && reader b then
    match indexed n (a.parents ++ b.parents) with
    | [] => none
    | p :: rest => some (SlotState.fromOrigins p rest)
    else none) = _
  rw [indexed_eq]

private theorem joinReads_result (hit : SlotState.joinReads? a b n = some t) :
    reader a ∧ reader b ∧ t = States.collect n (a.parents ++ b.parents) ∧ States.Plain n t := by
  rw [joinReads_shape] at hit
  split at hit <;> try contradiction
  rename_i both
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
  split at hit <;> try contradiction
  rename_i p rest eq
  have same : t = States.collect n (a.parents ++ b.parents) := by
    rw [States.collect, eq]
    exact Option.some.inj hit.symm
  subst t
  exact ⟨x, y, rfl, States.plain_collect (i := p) (by rw [States.parents_collect, eq]; exact List.mem_cons_self)⟩

private theorem joinReads_complete (ha : States.BoundedRead n a) (hb : States.BoundedRead n b) :
    a.joinReads? b n = some (States.collect n (a.parents ++ b.parents)) := by
  obtain ⟨i, hi⟩ := States.reader_parent ha.1
  have h : i ∈ (List.range n).filter (a.parents ++ b.parents).contains := by simp [ha.2 i hi, hi]
  rw [joinReads_shape, ha.1, hb.1]
  unfold States.collect
  cases eq : (List.range n).filter (a.parents ++ b.parents).contains <;> first | rfl | rw [eq] at h; contradiction

private theorem unprojected_plain (h : States.Plain n s) : unprojected s := by
  obtain ⟨i, hi⟩ := States.reader_parent h.1
  rw [h.2, States.parents_collect] at hi
  rw [h.2]
  unfold States.collect
  cases eq : (List.range n).filter s.parents.contains with
  | nil => rw [eq] at hi; contradiction
  | cons p ps => cases ps <;> rfl

/-- The extra unit of rank lets the source checker drop a field
    projection even when called with a malformed parent index. -/
def slotRank (n : Nat) : SlotState → Nat
  | .borrowed _ (some _) => n + 3
  | s => States.rank n s

theorem slotRank_bound (n : Nat) (s : SlotState) : slotRank n s ≤ n+3 := by
  have bound := States.rank_bound n s
  unfold slotRank
  split <;> omega

private theorem ordinary_rank (h : unprojected s) : slotRank n s = States.rank n s := by
  unfold unprojected at h
  split at h <;> first | contradiction | rfl

private theorem canonical_rank (plain : States.Plain n s) : slotRank n s ≤ n+1 := by
  have bound := List.length_filter_le (fun i => !s.parents.contains i) (List.range n)
  rw [ordinary_rank (unprojected_plain plain), States.rank, if_pos plain]
  simp only [List.length_range] at bound
  unfold States.missing
  split <;> omega

private theorem joinReads_rank {slot : Slot} (loan : slot.ty.isLoan) (merged : SlotState.joinReads? a b n = some t) :
    a = t ∨ slotRank n t < slotRank n a := by
  obtain ⟨read, _, eq, plain⟩ := joinReads_result merged
  by_cases old : States.Plain n a
  · have sub : a.parents ⊆ t.parents := by
      rw [eq]
      exact fun i hi => States.mem_collect.mpr ⟨States.plain_bound old hi, List.mem_append_left _ hi⟩
    have le : States.Below slot n a t := .inr (.inr ⟨read, loan, plain, sub⟩)
    rw [ordinary_rank (unprojected_plain plain), ordinary_rank (unprojected_plain old)]
    exact (States.domain slot n).growth le
  have high := canonical_rank plain
  have actual : a ≠ .maybeScalar := by intro eq; cases eq; contradiction
  right
  have large : n+2 ≤ slotRank n a := by
    unfold slotRank
    split
    · omega
    rw [States.rank, if_neg actual, if_neg old]
    omega
  omega

private inductive Source (slot : Slot) (n : Nat) (a b : SlotState) : SlotState → Prop where
  | shared (left : a = .borrowed p field) (right : b.origin? = some p) : Source slot n a b (.borrowed p)
  | union (loan : slot.ty.isLoan) (hit : a.joinReads? b n = some t) : Source slot n a b t
  | forget : Source slot n a b .maybeScalar

private theorem source_of_join (hit : joinDifferent slots i a b = .ok t) :
    Source slots[i]! slots.size a b t := by
  simp only [joinDifferent, pure_bind] at hit
  repeat' split at hit <;> try contradiction
  all_goals
    cases Except.ok.inj hit
    first | exact .shared rfl (eq_of_beq (by assumption)) | exact .union (by assumption) (by assumption) | exact .forget

private theorem rank_positive (diff : s ≠ .maybeScalar) : 0 < slotRank n s := by
  unfold slotRank
  split
  · omega
  · rw [States.rank, if_neg diff]
    split <;> omega

theorem joinDifferent_rank (hit : joinDifferent slots i a b = .ok t) :
    a = t ∨ slotRank slots.size t < slotRank slots.size a := by
  cases source_of_join hit with
  | @shared p field left _ =>
    subst a
    cases field with
    | none => exact .inl rfl
    | some ix =>
      right
      have bound := States.rank_bound slots.size (.borrowed p)
      change States.rank slots.size (.borrowed p) < slots.size + 3
      omega
  | union loan both => exact joinReads_rank loan both
  | forget =>
    by_cases same : a = .maybeScalar
    · exact .inl same
    right
    change States.rank slots.size .maybeScalar < _
    rw [States.rank, if_pos rfl]
    exact rank_positive same

private def choose (slots : Array Slot) (i : Nat) (a b : SlotState) : Result SlotState :=
  if a != b then joinDifferent slots i a b else .ok a

private abbrev Joined := MProd Bool Live

private def update (old : Live) (i : Nat) (z : Joined) (t : SlotState) :=
  if old[i]! != t then (⟨true, z.2.set! i t⟩ : Joined) else z

private def visit (slots : Array Slot) (old incoming : Live) (i : Nat) (z : Joined) :
    Result (ForInStep (Joined)) := do
  let t ← choose slots i old[i]! incoming[i]!
  return .yield (update old i z t)

private theorem walk_eq :
    joinLive slots old incoming =
      (do let ⟨changed, result⟩ ← forIn (List.range' 0 slots.size) (⟨false, old⟩ : Joined) (visit slots old incoming)
          return if changed then some result else none) := by
  simp only [joinLive, Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  congr 2
  funext i z
  cases z
  unfold visit choose update
  by_cases h : old[i]! != incoming[i]!
  · simp only [h, if_true, pure_bind]
    congr 1
    funext t
    split <;> rfl
  · simp [h, bind, Except.bind, pure, Except.pure]

private structure Progress (slots : Array Slot) (old incoming : Live) (i : Nat) (z : Joined) : Prop where
  length : z.2.size = old.size
  flag : z.1 = true ↔ z.2 ≠ old
  prior : ∀ k < i, choose slots k old[k]! incoming[k]! = .ok z.2[k]!
  rest : ∀ k, i ≤ k → z.2[k]! = old[k]!

private theorem at_start : Progress slots old incoming 0 (⟨false, old⟩ : Joined) :=
  ⟨rfl, by simp, by omega, by intros; rfl⟩

private theorem Progress.next (h : Progress slots old incoming i z) (bound : i < old.size)
    (selected : choose slots i old[i]! incoming[i]! = .ok t) :
    Progress slots old incoming (i+1) (update old i z t) := by
  unfold update
  by_cases new : old[i]! ≠ t
  · rw [if_pos (bne_iff_ne.mpr new)]
    have inside : i < z.2.size := by rwa [h.length]
    have chosen : (z.2.set! i t)[i]! = t := by simp [inside, getElem!_def, Array.getElem?_setIfInBounds]
    have kept : ∀ j ≠ i, (z.2.set! i t)[j]! = z.2[j]! := by
      intro j ne
      simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, Ne.symm ne]
    refine ⟨by simp [h.length], ?_, ?_, ?_⟩
    · simp only [true_iff]
      intro eq
      exact new (by rw [← eq]; exact chosen)
    · intro k lt
      by_cases same : k = i
      · subst k; simpa only [chosen] using selected
      simpa only [kept _ same] using h.prior k (by omega)
    · intro k ge
      exact (kept k (by omega)).trans (h.rest k (by omega))
  · have same : old[i]! = t := by simpa using new
    simp [same]
    refine ⟨h.length, h.flag, ?_, fun k ge => h.rest k (by omega)⟩
    intro k lt
    by_cases hit : k = i
    · subst k; rw [h.rest i (by omega), same]; simpa [same] using selected
    exact h.prior _ (by omega)

private theorem walk_ok (h : Progress slots old incoming i z) (bound : i + count ≤ old.size)
    (result : forIn (List.range' i count) z (visit slots old incoming) = .ok finish) :
    Progress slots old incoming (i + count) finish := by
  induction count generalizing i z with
  | zero => cases Except.ok.inj result; exact h
  | succ n ih =>
    rw [List.range', List.forIn_cons] at result
    obtain ⟨step, ok, rest⟩ := Result.bind_ok result
    obtain ⟨t, chosen, moved⟩ := Result.bind_ok ok
    cases Except.ok.inj moved
    have updated := h.next (by omega) chosen
    have next := ih updated (by omega) rest
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact next

private theorem selected {result : Option Live} (width : old.size = slots.size) (hit : joinLive slots old incoming = .ok result) :
    (result.getD old).size = old.size ∧ (result.isSome ↔ result.getD old ≠ old) ∧
      ∀ i < slots.size, choose slots i old[i]! incoming[i]! = .ok (result.getD old)[i]! := by
  rw [walk_eq] at hit
  obtain ⟨⟨changed, row⟩, visited, out⟩ := Result.bind_ok hit
  obtain ⟨size, flag, prior, _⟩ := walk_ok at_start (by omega) visited
  simp only [Nat.zero_add] at prior
  cases changed <;> cases Except.ok.inj out
  · simp at flag
    subst row
    exact ⟨rfl, by simp, prior⟩
  · exact ⟨size, flag, prior⟩

private theorem vote (h : choose slots i a b = .ok t) : a = t ∨ slotRank slots.size t < slotRank slots.size a := by
  unfold choose at h
  split at h
  · exact joinDifferent_rank h
  · exact .inl (Except.ok.inj h)

private def weight (n : Nat) (xs : List SlotState) := (xs.map (slotRank n)).sum

def frameRank (n : Nat) (s : Live) := weight n s.toList

theorem frameRank_bound (n : Nat) (s : Live) : frameRank n s ≤ s.size * (n+3) := by
  have bound (xs : List SlotState) : weight n xs ≤ xs.length * (n+3) := by
    induction xs with
    | nil => simp [weight]
    | cons x xs ih =>
      simpa [weight, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (slotRank_bound n x) ih
  simpa [frameRank] using bound s.toList

private theorem weight_improves {a b : List SlotState} (length : a.length = b.length)
    (each : ∀ (i : Nat) x y, a[i]? = some x → b[i]? = some y → x = y ∨ slotRank n y < slotRank n x) :
    a = b ∨ weight n b < weight n a := by
  induction a generalizing b with
  | nil => cases b <;> first | exact .inl rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      have first := each 0 x y rfl rfl
      have tail := ih (b := ys) (by simpa using length) (fun i v w hv hw => each (i+1) v w hv hw)
      rcases first with rfl | lt <;> rcases tail with rfl | more
      · exact .inl rfl
      all_goals right; simp only [weight, List.map_cons, List.sum_cons] at *; omega

/-- Each revision made by the production join spends at least one rank
    unit. The only premise on the previous input is its declared width. -/
theorem joinLive_strict (width : old.size = slots.size) (hit : joinLive slots old incoming = .ok (some updated)) :
    updated.size = slots.size ∧ frameRank slots.size updated < frameRank slots.size old := by
  obtain ⟨len, flag, prior⟩ := selected width hit
  simp only [Option.getD_some] at len flag prior
  refine ⟨len.trans width, ?_⟩
  have changed := flag.mp rfl
  rcases weight_improves (n := slots.size) (a := old.toList) (b := updated.toList)
      (by simp [len]) (by
        intro i x y a b
        rw [Array.getElem?_toList] at a b
        have check := prior i (width ▸ (Array.getElem?_eq_some_iff.mp a).1)
        simp [getElem!_def, a, b] at check
        exact vote check) with same | lt
  · exact (changed (Array.toList_inj.mp same.symm)).elim
  exact lt

end Vive.Core.Check
