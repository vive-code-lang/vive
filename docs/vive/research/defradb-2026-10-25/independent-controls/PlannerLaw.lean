import Std

namespace DefraPlanner

/- Rows are ordered occurrences in a finite scan of one snapshot. A candidate
   scan is an order-preserving selection from that scan, so it cannot invent
   occurrences or duplicate a visit. The exact predicate includes the query's
   residual predicate and the caller's visibility rule; both are pure here. -/
theorem exact_iff_complete {Row : Type} (rows : List Row)
    (candidate accept : Row → Bool) :
    (rows.filter candidate).filter accept = rows.filter accept ↔
      ∀ row ∈ rows, accept row = true → candidate row = true := by
  constructor
  · intro equal row member accepted
    have present : row ∈ rows.filter accept := List.mem_filter.mpr ⟨member, accepted⟩
    rw [← equal] at present
    exact (List.mem_filter.mp (List.mem_filter.mp present).1).2
  · intro complete
    rw [List.filter_filter]
    apply List.filter_congr
    intro row member
    cases h : accept row with
    | false => simp [h]
    | true => simp [h, complete row member h]

def page (offset limit : Nat) (rows : List α) : List α :=
  (rows.drop offset).take limit

theorem exact_page {Row : Type} (rows : List Row) (candidate accept : Row → Bool)
    (complete : ∀ row ∈ rows, accept row = true → candidate row = true)
    (offset limit : Nat) :
    page offset limit ((rows.filter candidate).filter accept) =
      page offset limit (rows.filter accept) := by
  rw [(exact_iff_complete rows candidate accept).mpr complete]

/- A raw budget splits an ordered stream into a visited prefix and an unseen
   suffix. A page asks for k = offset + limit accepted rows; observing hasNext
   may require one more. These are Nat counts, so a machine adapter must
   represent the sum or handle its overflow explicitly. -/
theorem refill_iff {Row : Type} (visited unseen : List Row) (accept : Row → Bool)
    (k : Nat) :
    (visited.filter accept).take k = ((visited ++ unseen).filter accept).take k ↔
      k ≤ (visited.filter accept).length ∨ unseen.filter accept = [] := by
  rw [List.filter_append, List.take_append_eq_append_take, List.self_eq_append_right,
    List.take_eq_nil_iff, Nat.sub_eq_zero_iff_le]

theorem budget_iff {Row : Type} (rows : List Row) (accept : Row → Bool) (b k : Nat) :
    ((rows.take b).filter accept).take k = (rows.filter accept).take k ↔
      k ≤ ((rows.take b).filter accept).length ∨ (rows.drop b).filter accept = [] := by
  simpa only [List.take_append_drop] using refill_iff (rows.take b) (rows.drop b) accept k

/- Row 0 is denied and row 1 is visible. Counting the raw first row loses 1. -/
example :
    ([0, 1].filter (· == 1)).take 1 = [1] ∧
      (([0, 1].take 1).filter (· == 1)) = ([] : List Nat) := by decide

/- Equal sets of IDs do not imply equal observations. -/
example :
    (∀ id : Nat, id ∈ [7] ↔ id ∈ [7, 7]) ∧
      page 1 1 ([7] : List Nat) ≠ page 1 1 [7, 7] := by
  exact ⟨by simp, by decide⟩

end DefraPlanner
