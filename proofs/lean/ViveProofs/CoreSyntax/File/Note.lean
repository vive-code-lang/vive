-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies
import ViveProofs.CoreSyntax.Comments.Note
import ViveProofs.CoreSyntax.File.Reader

/-! Header dispatch can skip a standalone slash note between
    declarations of a Surface-aware file. The extent reaches
    the end of the physical rows counted by the lexical scan. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Bodies (Context State directive afterNote)
open Vive.Source.Rows (Cursor Row)
open Vive.Surface.Lexer (noteRows?)

private theorem classified : directive headers r cur enabled = some (.note n) ↔
    cur = none ∧ enabled = true ∧ noteRows? r.slice = some n := by
  constructor
  · intro h
    unfold directive at h
    cases cur <;> simp only [Id.run,pure_bind] at h
    all_goals repeat' first | contradiction | split at h
    all_goals cases h
    exact ⟨rfl,by assumption,by assumption⟩
  · rintro ⟨rfl,rfl,found⟩
    simp [directive,found,Id.run]

theorem note_iff (h : Authored text r) :
    directive headers r cur enabled = some (.note n) ↔ cur = none ∧ enabled = true ∧ Comments.Note text r n := by
  rw [classified,Comments.note_iff h]

def endOf (first : Cursor) (rows : List Row) := rows.foldl (fun _ r => r.after) first

private theorem through (n : Nat) (rows : List Row) (c : Cursor) :
    (findBy (fun _ k => if k = 0 then none else some (k-1)) c n rows).1 = endOf c (rows.take n) := by
  induction n generalizing rows c with
  | zero => cases rows <;> rfl
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons r rs => exact ih rs r.after

theorem note_stop (h : Authored text r) (tail : Trace text r.after rows stop) :
    afterNote r n = endOf r.after (rows.take n) := by
  rw [afterNote,h.source,tail.seekBy_eq,through]

theorem note_step {ctx : Context} {s : State} (h : Authored text r) (tail : Trace text r.after rows stop)
    (none_ : s.blocks.current = none) (enabled : ctx.surfaceNotes) (comment : Comments.Note text r n) :
    ctx.step r s = .ok (s,r.after.extent (endOf r.after (rows.take n))) := by
  rw [Context.step,(note_iff h).mpr ⟨none_,enabled,comment⟩]
  dsimp only
  rw [note_stop h tail]; rfl

end ViveProofs.CoreSyntax.File
