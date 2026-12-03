-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index

/-! Cursors reachable by consuming physical source rows. Byte and
    line indices identify the same point in the file, including EOF.
    A multi-line reader must resume at one of these cursors. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row Cursor seek)

inductive CursorAt (text : String) : Cursor → Prop where
  | start : CursorAt text {}
  | next (here : CursorAt text c) (some_ : c.byte < text.utf8ByteSize) : CursorAt text (c.row text).after

theorem CursorAt.suffix (h : CursorAt text c) (doc : Document text rows last) :
    ∃ before tail, rows = before ++ tail ∧ before.length = c.number ∧ Trace text c tail last := by
  induction h with
  | start => exact ⟨[],rows,rfl,rfl,doc.trace⟩
  | next _ inside ih =>
    obtain ⟨pre,tail,split,idx,trace⟩ := ih
    cases trace with
    | eof end_ => omega
    | @step r tail _ _ _ first next =>
      refine ⟨pre++[r],tail,by simp [split],?_,?_⟩
      · simp [Row.after,Cursor.row,idx]
      · rwa [first]

theorem CursorAt.peek (h : CursorAt text c) (doc : Document text rows last) :
    rows[c.number]? = if c.byte < text.utf8ByteSize then some (c.row text) else none := by
  obtain ⟨before,tail,split,idx,read⟩ := h.suffix doc
  rw [split,←idx,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  cases read with
  | eof eof => simp [Nat.not_lt.mpr eof]
  | step lt e _ => simp [lt,e]

theorem CursorAt.index (h : CursorAt text c) (inside : c.byte < text.utf8ByteSize) :
    (Vive.Source.Rows.all text)[c.number]? = some (c.row text) := by
  obtain ⟨last,doc⟩ := all_iff.mp (rfl : (Vive.Source.Rows.all text).toList = _)
  simpa [inside] using h.peek doc

theorem CursorAt.authored (h : CursorAt text c) (inside : c.byte < text.utf8ByteSize) : Authored text (c.row text) :=
  (lookup (h.index inside)).2

theorem CursorAt.seekBy (h : CursorAt text c) (step : Row → α → Option α) (s : α) :
    CursorAt text (Vive.Source.Rows.seekBy text step c s).1 := by
  rw [Vive.Source.Rows.seekBy]
  split
  · rename_i inside
    dsimp only
    split
    · exact h
    · exact (h.next inside).seekBy step _
  · exact h
termination_by text.utf8ByteSize-c.byte
decreasing_by
  have := Vive.Source.Rows.lineEnd_ge text c.byte
  simp only [Cursor.row,Row.after]
  omega

theorem CursorAt.seek (h : CursorAt text c) : CursorAt text (Vive.Source.Rows.seek text pred c).1 :=
  h.seekBy _ _

theorem CursorAt.same (a : CursorAt text c) (b : CursorAt text d) (eq : c.number = d.number) : c = d := by
  induction a generalizing d with
  | start =>
    cases b with
    | start => rfl
    | next b i => simp [Row.after,Cursor.row] at eq
  | next a i ih =>
    cases b with
    | start => simp [Row.after,Cursor.row] at eq
    | next b j =>
      simp only [Row.after,Cursor.row] at eq
      rw [ih b (by omega)]

theorem CursorAt.mono (a : CursorAt text c) (b : CursorAt text d) (eq : c.number ≤ d.number) : c.byte ≤ d.byte := by
  induction b with
  | start =>
    have same := a.same .start (Nat.eq_zero_of_le_zero eq)
    rw [same]; exact Nat.le_refl _
  | @next d at_ enough ih =>
    by_cases full : c.number = (d.row text).after.number
    · rw [a.same (at_.next enough) full]; exact Nat.le_refl _
    · have := Vive.Source.Rows.lineEnd_ge text d.byte
      simp only [Row.after,Cursor.row] at eq full ⊢
      omega

theorem CursorAt.advance_to (a : CursorAt text c) (b : CursorAt text d) : CursorAt text (c.advance (c.extent d)) := by
  rcases Nat.le_total c.number d.number with forward | back
  · rwa [extent_eq (a.mono b forward) forward]
  · have e : c.extent d = {} := by
      simp [Cursor.extent,Nat.sub_eq_zero_of_le back,Nat.sub_eq_zero_of_le (b.mono a back)]
    rwa [e,no_advance]

theorem CursorAt.origin (h : CursorAt text c) : c = {} ∨ ∃ r, (Vive.Source.Rows.all text)[c.number - 1]? = some r ∧ c = r.after := by
  cases h with
  | start => exact .inl rfl
  | next here some_ => exact .inr ⟨_,here.index some_,rfl⟩

theorem Trace.reset (doc : Trace text c rows last) (initial : CursorAt text c) (mem : r ∈ rows) : CursorAt text r.after := by
  induction doc with
  | eof => simp at mem
  | step lt eq _ ih =>
    have next := initial.next lt
    rw [eq] at next
    rcases List.mem_cons.mp mem with rfl | tail
    · exact next
    · exact ih next tail

theorem cursorAt_iff : CursorAt text c ↔ c = {} ∨ ∃ r, (Vive.Source.Rows.all text)[c.number - 1]? = some r ∧ c = r.after := by
  constructor
  · exact CursorAt.origin
  rintro (rfl | ⟨r,mem,rfl⟩)
  · exact .start
  obtain ⟨last,doc⟩ := all_iff.mp (rfl : (Vive.Source.Rows.all text).toList = _)
  apply doc.trace.reset .start
  exact List.mem_of_getElem? (by simpa using mem)

end ViveProofs.CoreSyntax.File
