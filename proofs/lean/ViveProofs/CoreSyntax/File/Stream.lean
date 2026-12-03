-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import ViveProofs.CoreSyntax.Unicode.Lines

/-! A physical document is a sequence of LF-delimited rows, with an
    optional nonempty final row at EOF. The row after a trailing LF
    is absent. Empty rows within the document retain their ordinals. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row Cursor)
open Unicode (FirstLine)
open Text (Suffix width)

def row (source : String) (cursor : Cursor) (part : List Char) : Row :=
  ⟨cursor.number+1,source,⟨cursor.byte⟩,⟨cursor.byte + width part⟩⟩

inductive Stream (source : String) : Cursor → List Char → List Row → Cursor → Prop where
  | done : Stream source c [] [] c
  | last (full : part ≠ []) (line : '\n' ∉ part) :
      Stream source c part [row source c part] (row source c part).after
  | more (line : '\n' ∉ part) (next : Stream source (row source c part).after tail rows stop) :
      Stream source c (part ++ '\n' :: tail) (row source c part :: rows) stop

abbrev Document (text : String) := Stream text {} text.toList

theorem Stream.exists (source : String) (c : Cursor) (chars : List Char) : ∃ rs stop, Stream source c chars rs stop := by
  by_cases e : chars = []
  · subst chars; exact ⟨_,_,.done⟩
  obtain ⟨part,rest,h⟩ := FirstLine.exists chars
  obtain ⟨all,clean,end_⟩ := h
  cases rest with
  | nil =>
    rw [List.append_nil] at all
    exact ⟨_,_,.last e (all ▸ clean)⟩
  | cons ch tail =>
    have eq : ch = '\n' := by simpa using end_
    subst ch
    have lt : tail.length < chars.length := by rw [all]; simp; omega
    obtain ⟨rs,stop,read⟩ := Stream.exists source (row source c part).after tail
    rw [all]
    exact ⟨_,_,.more clean read⟩
termination_by chars.length

/-- Zero-copy rows that the stream reader visits sequentially. -/
inductive Trace (source : String) : Cursor → List Row → Cursor → Prop where
  | eof (end_ : source.utf8ByteSize ≤ c.byte) : Trace source c [] c
  | step (inside : c.byte < source.utf8ByteSize) (first : c.row source = r)
      (next : Trace source r.after tail stop) : Trace source c (r :: tail) stop

private theorem cursor_row (h : Suffix source c.byte remaining) (line : FirstLine remaining part rest) :
    (c : Cursor).row source = row source c part := by
  have eq := (lineEnd_iff (by rw [h.size]; omega)).mpr (line.boundary h)
  simp only [Cursor.row,row,eq]

private theorem start_lt (h : Suffix s i chars) (content : chars ≠ []) : i < s.utf8ByteSize := by
  rw [h.size]; exact Nat.lt_add_of_pos_right (Text.width_pos content)

theorem Stream.trace (h : Stream s c chars rows stop) (start : Suffix s c.byte chars) : Trace s c rows stop := by
  induction h with
  | done => exact .eof (Nat.le_of_eq start.empty.symm)
  | @last part c full line =>
    have split_ : FirstLine part part [] := ⟨by simp,line,.inl rfl⟩
    refine .step (start_lt start full) (cursor_row start split_) (.eof ?_)
    rw [start.size]; exact Nat.le_succ _
  | @more part c tail rs stop line next ih =>
    have split_ : FirstLine (part ++ '\n' :: tail) part ('\n' :: tail) := ⟨rfl,line,.inr rfl⟩
    exact .step (start_lt start (by simp)) (cursor_row start split_) (ih start.advance.tail)

theorem Trace.unique (a : Trace s c xs stop) (b : Trace s c ys other) : xs = ys ∧ stop = other := by
  induction a generalizing ys other with
  | eof h =>
    cases b with
    | eof => exact ⟨rfl,rfl⟩
    | step lt => omega
  | step lt first next ih =>
    cases b with
    | eof h => omega
    | step _ row tail =>
      cases first.symm.trans row
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem trace_iff (h : Suffix s c.byte chars) : Trace s c rows stop ↔ Stream s c chars rows stop := by
  refine ⟨?_,fun a => a.trace h⟩
  intro trace
  obtain ⟨rs,last,lines⟩ := Stream.exists s c chars
  obtain ⟨rfl,rfl⟩ := trace.unique (lines.trace h)
  exact lines

theorem Document.trace (h : Document s rows stop) : Trace s {} rows stop := Stream.trace h (Suffix.start _)

theorem Document.exists (s : String) : ∃ rows stop, Document s rows stop := Stream.exists ..

theorem Trace.numbers (lines : Trace s c rows stop) : stop.number = c.number + rows.length := by
  induction lines with
  | eof => simp
  | step _ e _ ih => rw [ih,←e]; simp [Row.after,Cursor.row]; omega

theorem Trace.index (lines : Trace s c rows stop) (h : rows[i]? = some r) : r.number = c.number + i + 1 := by
  induction lines generalizing i with
  | eof => simp at h
  | step _ e _ ih =>
    cases i with
    | zero => cases h; rw [←e]; rfl
    | succ i => rw [ih h,←e]; simp [Row.after,Cursor.row]; omega

end ViveProofs.CoreSyntax.File
