-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Cursor

/-! A reader of a physical row can claim a following group of
    additional rows. The semantic walk indexes its next input by
    the count of consumed rows in the original document. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row HeaderRow Extent Cursor foldM visit)
open Header (bind_iff)

inductive Walk (rows : List Row) (event : Row → α → α → Extent → Prop) : Nat → α → α → Prop where
  | eof (empty : rows[i]? = none) : Walk rows event i a a
  | next (hit : rows[i]? = some r) (see : event r a b skip) (tail : Walk rows event (i + 1 + skip.lines) b z) :
      Walk rows event i a z

theorem Walk.one (hit : rows[i]? = some r) :
    Walk rows event i a z ↔ ∃ b skip, event r a b skip ∧ Walk rows event (i+1+skip.lines) b z := by
  constructor
  · intro w
    cases w with
    | eof nil => rw [nil] at hit; cases hit
    | next here step tail =>
      cases Option.some.inj (here.symm.trans hit)
      exact ⟨_,_,step,tail⟩
  · rintro ⟨_,_,e,t⟩; exact .next hit e t

theorem Walk.end_ (empty : rows[i]? = none) : Walk rows event i a z ↔ a = z := by
  constructor
  · intro w
    cases w with
    | eof => rfl
    | next hit => rw [empty] at hit; cases hit
  · rintro rfl; exact .eof empty

structure AgreementFor (toRow : ρ → Row) (text : String) (step : ρ → α → Except String (α × Extent))
    (event : Row → α → α → Extent → Prop) : Prop where
  action : ∀ r, Authored text (toRow r) → CursorAt text (toRow r).after →
    ∀ a b k, step r a = .ok (b,k) ↔ event (toRow r) a b k
  resume : ∀ r, Authored text r → CursorAt text r.after → ∀ a b k, event r a b k → CursorAt text (r.after.advance k)

abbrev Agreement (text : String) (step : Row → α → Except String (α × Extent)) :=
  AgreementFor (fun r => r) text step

theorem visit_iff (doc : Document text rows last) (local_ : AgreementFor HeaderRow.toRow text step event)
    (at_ : CursorAt text c) :
    visit text step c.byte c.number a = .ok z ↔ Walk rows event c.number a z := by
  rw [visit]
  have pos := at_.peek doc
  by_cases inside : c.byte < text.utf8ByteSize
  · rw [if_pos inside] at pos
    rw [dif_pos inside,Walk.one pos,bind_iff]
    let r := c.row text
    let head : HeaderRow := ⟨r,Nat.le_of_lt inside,rfl⟩
    have authored := at_.authored inside
    have progress := local_.resume r authored (at_.next inside)
    constructor
    · rintro ⟨⟨b,skip⟩,one,tail⟩
      have h := (local_.action head authored (at_.next inside) ..).mp one
      exact ⟨b,skip,h,(visit_iff doc local_ (progress _ _ _ h)).mp tail⟩
    · rintro ⟨b,skip,h,tail⟩
      exact ⟨(b,skip),(local_.action head authored (at_.next inside) ..).mpr h,(visit_iff doc local_ (progress _ _ _ h)).mpr tail⟩
  · rw [if_neg inside] at pos
    rw [dif_neg inside,Walk.end_ pos]
    simp [pure,Except.pure]
termination_by text.utf8ByteSize-c.byte
decreasing_by all_goals exact c.progress ‹_› _

theorem walk_iff (doc : Document text rows last) (local_ : Agreement text step event) (at_ : CursorAt text c) :
    foldM text step c a = .ok z ↔ Walk rows event c.number a z := by
  exact visit_iff doc ⟨fun r => local_.action r.toRow,local_.resume⟩ at_

end ViveProofs.CoreSyntax.File
