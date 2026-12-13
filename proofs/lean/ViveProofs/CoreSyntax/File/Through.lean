-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.CoreSyntax.File.Cursor

/-! Consuming the continued rows of a header preserves physical
    source coordinates and resumes at an authored cursor. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row Cursor)

theorem Authored.through (h : Authored text r) (n : Nat) : Authored text (r.through n) := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    rw [Row.through,h.source]
    split
    · rename_i inside
      obtain ⟨tail,begin_⟩ := h.after (by simp only [Row.after] at inside; omega)
      obtain ⟨rows,stop,stream⟩ := Stream.exists text r.after tail
      cases stream.trace begin_ with
      | eof end_ => omega
      | step _ first _ =>
        apply ih
        rw [first]
        exact stream.authored begin_ _ (by simp)
    · exact h

theorem through_bounds (r : Row) (n : Nat) :
    r.after.byte ≤ (r.through n).after.byte ∧ r.after.number ≤ (r.through n).after.number := by
  induction n generalizing r with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [Row.through]
    split
    · have more := ih (r.after.row r.slice.str)
      have first := Vive.Source.Rows.lineEnd_ge r.slice.str r.after.byte
      simp only [Row.after,Cursor.row] at more first ⊢
      omega
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem CursorAt.through (p : CursorAt text r.after) (row : Authored text r) (n : Nat) :
    CursorAt text (r.through n).after := by
  induction n generalizing r with
  | zero => exact p
  | succ n ih =>
    rw [Row.through,row.source]
    split
    · rename_i inside
      exact ih (p.next inside) (p.authored inside)
    · exact p

theorem CursorAt.headerSkip (p : CursorAt text r.after) (row : Authored text r) (n : Nat) :
    CursorAt text (r.after.advance (r.headerSkip n)) := by
  cases n with
  | zero => simpa only [Row.headerSkip,no_advance] using p
  | succ n => exact p.advance_to (p.through row (n+1))

theorem CursorAt.declarationSkip (p : CursorAt text r.after) (row : Authored text r) (n : Nat) (instr : Bool) :
    CursorAt text (r.after.advance (r.declarationSkip n instr)) := by
  unfold Row.declarationSkip
  split
  · exact p.headerSkip row n
  rw [row.source]
  exact p.advance_to ((p.through row n).seekBy _ _)

end ViveProofs.CoreSyntax.File
