-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Event

/-! The cache of prepared multi-row interfaces records positions in
    the same physical row stream. All other routes recover their
    continuation directly from the authored text. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (Declaration)
open Vive.Source.Bodies (Context State Interfaces directive)
open Vive.Source.Rows (Row Cursor Extent)

def Aligned (text : String) (prepared : Interfaces) :=
  ∀ (n : Nat) (at_ : Cursor) ds, prepared[n]? = some (at_.number,⟨at_.byte⟩,ds) → CursorAt text at_

theorem Aligned.empty (text : String) : Aligned text {} := by
  intro n at_ ds entry
  simp at entry

theorem Aligned.insert (p : Aligned text prepared) (h : CursorAt text stop) :
    Aligned text (prepared.insert key (stop.number,⟨stop.byte⟩,ds)) := by
  intro n pos group hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases stop; cases pos; cases hit; exact h
  · exact p _ _ _ hit

private theorem selected (h : directive ps r owner flag = some (.interface stop ds)) :
    ps[r.number]? = some (stop.number,⟨stop.byte⟩,ds) := by
  unfold directive at h
  cases owner <;> simp only [Id.run,pure_bind] at h
  all_goals repeat' first | contradiction | split at h
  all_goals cases h <;> assumption

theorem Event.resume (p : Aligned text ctx.interfaces) (pos : Authored text r) (at_ : CursorAt text r.after)
    (h : Event text ctx r s t skip) : CursorAt text (r.after.advance skip) := by
  unfold Event at h
  cases route : directive ctx.interfaces r s.blocks.current ctx.surfaceNotes with
  | none => rw [route] at h; rwa [h.2,no_advance]
  | some k =>
    rw [route] at h
    cases k with
    | arithmetic | namespace_ | places | siblings =>
      obtain ⟨_,_,_,rfl⟩ := h; rwa [no_advance]
    | note n =>
      rw [h.2]
      apply at_.advance_to
      unfold Vive.Source.Bodies.afterNote
      rw [pos.source]
      exact at_.seekBy _ _
    | metadata => rwa [h.2,no_advance]
    | interface stop ds =>
      have target := p _ stop ds (selected route)
      rw [h.2]
      exact at_.advance_to target
    | logical =>
      change LogicalStep text ctx r s t skip at h
      unfold LogicalStep at h
      dsimp only at h
      split at h
      · obtain ⟨_,_,_,rfl⟩ := h; rwa [no_advance]
      · obtain ⟨_,_,_,span,_,_,eq⟩ := h
        rw [eq]
        exact span.resume pos at_
    | surface d =>
      obtain ⟨src,input,_,_,_,_,_,capture,_,eq⟩ := h
      rw [eq,←pos.source]
      rw [←pos.source] at input at_
      exact capture.resume input at_

end ViveProofs.CoreSyntax.File
