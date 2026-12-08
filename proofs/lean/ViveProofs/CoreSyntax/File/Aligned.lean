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

/-- Each content row in the indented prefix contributes one pipe member,
    with its original number, to the current assembly declaration. -/
theorem Trace.instructions (h : Trace text c rows last) (out) :
    (Vive.Source.AssemblyText.read roles text indent file c out).2.toList = out.toList ++
      (rows.takeWhile fun r => Vive.Source.AssemblyText.inside r.slice indent).filterMap
        (Vive.Source.AssemblyText.member roles (Vive.Source.AssemblyText.quoteBraces out) file) := by
  unfold Vive.Source.AssemblyText.read
  generalize Vive.Source.AssemblyText.quoteBraces out = braces
  induction h generalizing out with
  | eof end_ => rw [Vive.Source.AssemblyText.readRows,dif_neg (Nat.not_lt.mpr end_)]; simp
  | @step r _ _ _ inside first _ ih =>
    rw [Vive.Source.AssemblyText.readRows,dif_pos inside,first]
    by_cases keep : Vive.Source.AssemblyText.inside r.slice indent
    · simp only [keep,if_true,ih]
      cases e : Vive.Source.AssemblyText.member roles braces file r <;> simp [keep,e,List.append_assoc]
    · simp [keep]

private theorem stop (h : CursorAt text c) (body) :
    CursorAt text (Vive.Source.AssemblyText.readRows roles braces text indent file c body).1 := by
  rw [Vive.Source.AssemblyText.readRows]
  split
  · rename_i inside
    dsimp only
    split
    · exact stop (h.next inside) _
    · exact h
  · exact h
termination_by text.utf8ByteSize-c.byte
decreasing_by
  have := Vive.Source.Rows.lineEnd_ge text c.byte
  simp only [Cursor.row,Row.after]
  omega

theorem Event.resume (p : Aligned text ctx.interfaces) (pos : Authored text r) (at_ : CursorAt text r.after)
    (h : Event text ctx r s t skip) : CursorAt text (r.after.advance skip) := by
  unfold Event at h
  cases route : directive ctx.interfaces r s.blocks.current ctx.surfaceNotes with
  | none => rw [route] at h; rwa [h.2.1,no_advance]
  | some k =>
    rw [route] at h
    cases k with
    | arithmetic | namespace_ | places | fileGroup =>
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
      · obtain ⟨_,_,rfl⟩ := h; rwa [no_advance]
      split at h
      · obtain ⟨_,_,_,rfl⟩ := h; rwa [no_advance]
      · obtain ⟨_,_,_,span,_,_,eq⟩ := h
        rw [eq]
        exact span.resume pos at_
    | instructions d =>
      dsimp only at h
      split at h
      · contradiction
      rw [h.2.2.2]
      exact at_.advance_to (stop at_ _)
    | surface d =>
      obtain ⟨src,input,_,_,_,_,_,capture,_,eq⟩ := h
      rw [eq,←pos.source]
      rw [←pos.source] at input at_
      exact capture.resume input at_

end ViveProofs.CoreSyntax.File
