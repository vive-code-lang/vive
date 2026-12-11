-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Input

/-! Positions inside a surrogate pair or beyond EOF still select a whole scalar prefix. -/
namespace ViveProofs.Diagnostics.Editor.Position
open Vive.Editor
open Vive.Source.Encoding (Offset locate)
open ViveProofs.Text (width)
open Text.Coordinates (count)

/-- The byte offset denotes the end of the prefix. Extra bytes are
    possible only after consuming the entire document. -/
def Fits (c : Cut) (base : Nat) (pos : String.Pos) :=
  ∃ pad, pos = ⟨base+width c.left+pad⟩ ∧ (pad = 0 ∨ c.right = [])

private theorem reached (front xs : List Char) (copy : s.toList = front ++ xs) (n : Nat) :
    Fits (takeUnits units xs n) (width front)
      ⟨(locate (Document.fileMap s).wide Offset.utf16 (width16 front+n)).byte⟩ := by
  induction xs generalizing front n with
  | nil =>
    have past := Text.Coordinates.outer .utf16 ((marks s).trans (congrArg _ copy)) (pad := n) (.inr rfl)
    unfold count at past
    rw [past]
    cases n <;> exact ⟨_,rfl,.inr rfl⟩
  | cons c cs ih =>
    cases n with
    | zero =>
      have stop := atBoundary .utf16 copy
      unfold count at stop
      rw [Nat.add_zero,stop]
      exact ⟨0,rfl,.inl rfl⟩
    | succ n =>
      by_cases enough : units c ≤ n+1
      · have split : s.toList = (front ++ [c]) ++ cs := by simpa using copy
        have next := ih (front ++ [c]) split (n+1-units c)
        have eq : width16 (front ++ [c]) + (n+1-units c) = width16 front + (n+1) := by simp;omega
        rw [eq] at next
        simpa [Fits,takeUnits,Cut.prepend,Nat.add_assoc] using next
      · have inside := Text.Coordinates.interior ((marks s).trans (congrArg _ copy))
          (Nat.zero_lt_succ n) (Nat.lt_of_not_ge enough)
        have rem : n+1-units c = 0 := by omega
        rw [inside]
        exact ⟨0,by simp [count,takeUnits,Cut.prepend,rem],.inl rfl⟩

theorem reached_at (s : String) (p : Lean.Lsp.Position) :
    Fits (divide s.toList p) 0 (Document.offset (Document.fileMap s) p) := by
  let row := takeUnits lf s.toList p.line
  have copy : s.toList = row.left ++ row.right := takeUnits_join ..
  rw [offset_eq,start_at]
  change Fits ((takeUnits units row.right p.character).prepend row.left) 0 _
  simpa [Fits,Cut.prepend] using reached row.left row.right copy p.character

end ViveProofs.Diagnostics.Editor.Position
