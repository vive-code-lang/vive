-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments.Spans
import ViveProofs.CoreSyntax.Comments.Region

/-! A private inference span begins at a visible physical row.
    Include exactly the consecutive masked rows that follow it.
    The last included row may end with a live statement. -/
namespace ViveProofs.CoreSyntax.Comments
open Vive.Source.Comments (gather hidden spans)
open Vive.Source.Rows (Row)
open File (Document)

/-- Stop at the final byte of the consecutive masked row prefix. -/
inductive Through (text : String) : List Row → Option String.Pos → Prop where
  | eof : Through text [] none
  | visible (h : ¬Masked text r.number) : Through text (r :: rs) none
  | covered (h : Masked text r.number) (next : Through text rs stop) :
      Through text (r :: rs) (some (stop.getD r.slice.stopPos))

private def pass (text : String) (rows : List Row) := rows.foldr (gather (hidden text)) (none,[])

private theorem through_iff (text : String) : Through text rows stop ↔ (pass text rows).1 = stop := by
  constructor
  · intro h
    induction h with
    | eof => rfl
    | visible h => simp [pass,gather,hidden_iff,h]
    | covered h _ ih =>
      unfold pass at ih
      simp [pass,gather,hidden_iff,h,ih]
  · rintro rfl
    induction rows with
    | nil => exact .eof
    | cons r rs ih =>
      by_cases m : Masked text r.number
      · simpa [pass,gather,hidden_iff,m] using Through.covered (r := r) m ih
      · simpa [pass,gather,hidden_iff,m] using Through.visible (rs := rs) (r := r) m

def SpanAt (text : String) (rows : List Row) (code : String) (n : Nat) :=
  ∃ pre r rs stop, rows = pre ++ r :: rs ∧ n = r.number ∧ ¬Masked text n ∧ Through text rs stop ∧
    code = r.slice.str.extract r.slice.startPos (stop.getD r.slice.stopPos)

private theorem span_cons (text : String) (r : Row) (rs : List Row) :
    SpanAt text (r::rs) code n ↔
      (n = r.number ∧ ¬Masked text n ∧ ∃ stop, Through text rs stop ∧
        code = r.slice.str.extract r.slice.startPos (stop.getD r.slice.stopPos)) ∨ SpanAt text rs code n := by
  constructor
  · rintro ⟨pre,first,tail,stop,rows,index,seen,end_,span⟩
    cases pre with
    | nil => cases rows; exact .inl ⟨index,seen,stop,end_,span⟩
    | cons a as => exact .inr ⟨as,_,_,_,(List.cons.inj rows).2,index,seen,end_,span⟩
  · rintro (⟨i,h,stop,end_,text_⟩ | ⟨pre,first,tail,stop,rows,i,h,end_,text_⟩)
    · exact ⟨[],r,rs,stop,rfl,i,h,end_,text_⟩
    · exact ⟨r::pre,first,tail,stop,congrArg (r::·) rows,i,h,end_,text_⟩

private theorem member_iff (text : String) (rows : List Row) :
    (code,n) ∈ (pass text rows).2 ↔ SpanAt text rows code n := by
  induction rows with
  | nil => simp [pass,SpanAt]
  | cons r rs ih =>
    rw [span_cons]
    change (code,n) ∈ (gather (hidden text) r (pass text rs)).2 ↔ _
    rw [←ih]
    by_cases m : Masked text r.number <;> by_cases k : n = r.number <;>
      simp [gather,hidden_iff,m,k,through_iff]

theorem spans_iff (text : String) : (code,n) ∈ spans text ↔
    ∃ rows stop, Document text rows stop ∧ SpanAt text rows code n := by
  rw [spans,←Array.foldr_toList]
  change (code,n) ∈ (pass text (Vive.Source.Rows.all text).toList).2 ↔ _
  rw [member_iff]
  constructor
  · intro h
    obtain ⟨stop,doc⟩ := File.all_iff.mp (rfl : (Vive.Source.Rows.all text).toList = _)
    exact ⟨_,_,doc,h⟩
  · rintro ⟨rows,stop,doc,h⟩
    rwa [doc.all]

end ViveProofs.CoreSyntax.Comments
