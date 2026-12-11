-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Units
import ViveProofs.Diagnostics.Editor.Position.Lines

/-! Incoming UTF-16 offsets at every scalar boundary map to the exact byte position. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

@[simp] theorem width16_nil : width16 [] = 0 := rfl

@[simp] theorem width16_cons : width16 (c :: xs) = units c + width16 xs := by simp [width16]

@[simp] theorem width16_append (xs ys) : width16 (xs ++ ys) = width16 xs + width16 ys := by
  induction xs <;> simp [*,Nat.add_assoc]

/-- Consuming the UTF-16 representation of a scalar moves to its
    successor byte boundary, even for a two-unit supplementary scalar. -/
theorem consumed {xs : List Char} (h : Suffix s i (c :: xs)) (extra : Nat) :
    Document.advance s ⟨i⟩ (units c + extra) = Document.advance s ⟨i + c.utf8Size⟩ extra := by
  have nxt : s.next ⟨i⟩ = ⟨i + c.utf8Size⟩ := by rw [String.next,h.char]; rfl
  by_cases bmp : c.val ≤ 0xffff
  · have first : units c = 1 := by simp [units,bmp]
    rw [first,Nat.add_comm 1]
    cases extra with
    | zero => simp [Document.advance,nxt]
    | succ n => simp [Document.advance,h.char,Document.units16,bmp,nxt]
  · have two : units c = 2 := by simp [units,bmp]
    rw [two,Nat.add_comm 2]
    simp [Document.advance,h.char,Document.units16,bmp,nxt]

theorem consumed_all (xs : List Char) (h : Suffix s i (xs ++ rest)) :
    Document.advance s ⟨i⟩ (width16 xs) = ⟨i+width xs⟩ := by
  induction xs generalizing i with
  | nil => simp [Document.advance]
  | cons c cs ih =>
    have head : Suffix s i (c :: (cs ++ rest)) := h
    rw [width16_cons,consumed head,ih head.tail]
    simp only [ViveProofs.Text.width_cons,Nat.add_assoc]

theorem offset_in (start : Boundary rows) (source : s.toList = rows ++ line ++ tail) :
    Document.offset (Document.fileMap s) ⟨rows.count '\n',width16 line⟩ = ⟨width (rows ++ line)⟩ := by
  rw [List.append_assoc] at source
  have suf : Suffix s (width rows) (line ++ tail) := ⟨rows,String.ext source,rfl⟩
  simp only [Document.offset,Document.lineStart,lineStart start source,Option.getD_some]
  exact (consumed_all line suf).trans (by simp)


end Position

end ViveProofs.Diagnostics.Editor
