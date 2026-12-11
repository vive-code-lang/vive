-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.CoreSyntax.File.Reader
import ViveProofs.CoreSyntax.File.Location

/-! Index the original rows once for repeated body lookup. The
    array is exactly the LF-delimited stream used by the file
    reader, including each physical line's source substring. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Cursor Row)

theorem Trace.collectWith (h : Trace text c rows stop) (pick : Row → Option α) (out : Array α) :
    (Vive.Source.Rows.collectWith text pick c out).toList = out.toList ++ rows.filterMap pick := by
  induction h generalizing out with
  | eof end_ => rw [Vive.Source.Rows.collectWith,dif_neg (Nat.not_lt.mpr end_)]; simp
  | @step r _ _ _ inside first _ ih =>
    rw [Vive.Source.Rows.collectWith,dif_pos inside,first,ih]
    cases e : pick r <;> simp [e]

theorem Trace.collected (h : Trace s c rows last) (out : Array Row) :
    (Vive.Source.Rows.collect s c out).toList = out.toList ++ rows := by
  simpa [Vive.Source.Rows.collect] using h.collectWith some out

theorem Document.all (h : Document src rows stop) : (Vive.Source.Rows.all src).toList = rows := h.trace.collected #[]

theorem all_iff : (Vive.Source.Rows.all src).toList = rows ↔ ∃ stop, Document src rows stop := by
  constructor
  · intro eq
    obtain ⟨rs,stop,h⟩ := Document.exists src
    rw [h.all] at eq
    exact ⟨stop,eq ▸ h⟩
  · rintro ⟨_,h⟩; exact h.all

theorem lookup (h : (Vive.Source.Rows.all text)[i]? = some r) : r.number = i + 1 ∧ Authored text r := by
  obtain ⟨stop,rows⟩ := all_iff.mp (rfl : (Vive.Source.Rows.all text).toList = _)
  apply rows.index
  simpa using h

theorem Trace.after (doc : Trace text c rows stop) (eq : rows = pre ++ r :: tail) : Trace text r.after tail stop := by
  induction pre generalizing c rows with
  | nil =>
    rw [eq] at doc
    cases doc with | step _ _ next => exact next
  | cons head pre ih =>
    rw [eq] at doc
    cases doc with | step _ _ next => exact ih next rfl

theorem indented_eq (doc : Document text rows stop) (split : rows = pre ++ r :: tail) :
    let next := (findBy Vive.Source.Rows.indentStep r.after 0 tail).1
    Vive.Source.Rows.indented r = (text.extract ⟨r.after.byte⟩ ⟨next.byte⟩,next) := by
  have mem : r ∈ rows := by simp [split]
  have src := (Stream.authored doc (Text.Suffix.start _) _ mem).source
  have seek := (doc.trace.after split).seekBy_eq Vive.Source.Rows.indentStep 0
  simp only [Vive.Source.Rows.indented,Vive.Source.Rows.endIndented,src,seek]

end ViveProofs.CoreSyntax.File
