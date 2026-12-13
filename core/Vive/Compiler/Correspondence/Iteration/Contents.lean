-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.History

/-! Recover an entire row in the order its elements were supplied to
    the binder, including the prefix visible before an interruption. -/
namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

def Mark.word : Mark → Option UInt64
  | .received _ _ w => some w
  | _ => none

abbrev delivered (xs : List Mark) := xs.filterMap Mark.word

private theorem trace_payload (inside : .received i src w ∈ RowPoint.trace r row s ok t point) :
    src = .table row.payload.words := by
  cases point <;> simp only [RowPoint.trace] at inside
  all_goals repeat' first | split at inside
  all_goals simp_all

private theorem marks_payload {r : Range} (location : r.row = some row)
    (inside : .received i src w ∈ r.marks pc s ok sample t) : src = .table row.payload.words := by
  have binder : r.delayed := by cases h : r.delivery <;> simp_all [Range.row,Range.delayed]
  have plain : r.delivery.watches (targetEvent sample) = false := by
    cases h : r.delivery <;> simp_all [Range.row,Delivery.watches]
  simp only [Range.marks,plain,Bool.false_eq_true,↓reduceIte] at inside
  unfold Range.normalMarks at inside
  split at inside
  · rename_i actual point picked
    cases Option.some.inj ((Range.rowAt_mem picked).symm.trans location)
    exact trace_payload inside
  · rename_i empty
    have missing : r.pointAt pc = none := by
      cases h : r.pointAt pc <;> simp_all [Range.rowAt]
    have ne : pc ≠ r.seed ∧ pc ≠ r.body := by
      unfold Range.pointAt at missing
      repeat' first | split at missing
      all_goals simp_all
    simp only [Range.directMarks,ne.1,ne.2,decide_false,Bool.false_and,Bool.false_eq_true,binder,↓reduceIte] at inside
    split at inside
    · split at inside
      · simp at inside
      · split at inside <;> simp_all
    · split at inside <;> cases ok <;> simp_all <;> split at inside <;> simp_all

theorem Records.payload {r : Range} (trace : Records r p dec policy args pc s events marks)
    (location : r.row = some row) (inside : .received i src w ∈ marks) :
    src = .table row.payload.words := by
  induction trace with
  | begin => simp at inside
  | jump _ _ ih | transfer _ _ _ ih => exact ih inside
  | action _ _ _ ih =>
    cases List.mem_append.mp inside with
    | inl prior => exact ih prior
    | inr next => exact marks_payload location next

private theorem delivered_eq (xs : List Mark) (f : Nat → Option UInt64)
    (reads : ∀ i src w, .received i src w ∈ xs → f i = some w) :
    delivered xs = (positions .binder xs).filterMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun i src w member => reads i src w (List.mem_cons_of_mem _ member))
    cases a <;> simp only [delivered,positions,List.filterMap_cons,Mark.position,Mark.word] <;> try exact tail
    case received i input value =>
      rw [reads i input value (by simp)]
      exact congrArg (List.cons value) tail

private theorem slice (values : List α) (i n : Nat) :
    (List.range' i n).filterMap (values[·]?) = (values.drop i).take n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.filterMap_cons,ih]
    by_cases valid : i < values.length
    · rw [List.drop_eq_getElem_cons valid,List.getElem?_eq_getElem valid]; rfl
    · have a : values.length ≤ i := by omega
      have b : values.length ≤ i+1 := by omega
      simp [List.drop_eq_nil_of_le a,List.drop_eq_nil_of_le b,List.getElem?_eq_none a]

private theorem rowValues {r : Range} (trace : Records r p dec policy args pc s events marks)
    (valid : Valid r p args.size) (location : r.row = some row) (segment : ∀ x ∈ xs, x ∈ marks)
    (positions_ : positions .binder xs = List.range' lo n) :
    delivered xs = (row.payload.words.toList.drop lo).take n := by
  obtain ⟨_,walk⟩ := valid.follows trace
  have values := delivered_eq xs (fun i => row.payload.words.toList[i]?) (by
    intro i src w item
    have read := walk.received (segment _ item)
    rw [trace.payload location (segment _ item)] at read
    simpa [Input.at] using read)
  rw [values,positions_,slice]

/-- The prefix delivered for a table row is exactly the corresponding
    prefix of the selected row's content. -/
theorem Valid.rowPrefix {r : Range} (proof : Valid r p args.size) (location : r.row = some row)
    (trace : Records r p dec policy args pc s events
      (pre ++ .selected row key lo hi :: .begin lo hi :: xs ++ post)) (laps : xs.all Mark.lap) :
    ∃ content, row.contents key = some content ∧ delivered xs = content.take (positions .binder xs).length := by
  obtain ⟨cur,walk⟩ := proof.follows trace
  have bounds := walk.selected (row := row) (key := key) (lo := lo) (hi := hi) (by simp)
  have path : Chain .outside ((pre ++ [.selected row key lo hi]) ++ .begin lo hi :: xs ++ post) cur := by
    simpa [List.append_assoc] using walk
  obtain ⟨order,max⟩ := path.ordered laps .binder
  refine ⟨(row.payload.words.toList.drop lo).take (hi-lo),by simp [Row.contents,bounds],?_⟩
  rw [List.take_take,Nat.min_eq_left max]
  exact rowValues trace proof location (by simp +contextual) order

/-- On a false guard the received words reconstruct the complete row. -/
theorem Valid.rowExact {r : Range} (proof : Valid r p args.size) (location : r.row = some row)
    (trace : Records r p dec policy args pc s events
      (pre ++ .selected row key lo hi :: .begin lo hi :: xs ++ .exhausted :: post)) (laps : xs.all Mark.lap) :
    row.contents key = some (delivered xs) := by
  obtain ⟨cur,walk⟩ := proof.follows trace
  have bounds := walk.selected (row := row) (key := key) (lo := lo) (hi := hi) (by simp)
  have path : Chain .outside ((pre ++ [.selected row key lo hi]) ++ .begin lo hi :: xs ++ .exhausted :: post) cur := by
    simpa [List.append_assoc] using walk
  rw [rowValues trace proof location (by simp +contextual) (path.exactly laps .binder)]
  simp [Row.contents,bounds]

end Vive.Compiler.Correspondence.Iteration
