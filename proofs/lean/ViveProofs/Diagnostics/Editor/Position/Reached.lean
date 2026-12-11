-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Divide

/-! Positions inside a surrogate pair or beyond EOF still select a whole scalar prefix. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

private theorem progressing (s : String) (p : String.Pos) : ∀ n, p.byteIdx ≤ (Document.advance s p n).byteIdx
  | 0 => Nat.le_refl _
  | 1 => Nat.le_add_right ..
  | n+2 => by
    have step : p.byteIdx ≤ (s.next p).byteIdx := Nat.le_add_right ..
    rw [Document.advance]
    split
    · exact Nat.le_trans step (progressing s (s.next p) (n+1))
    · exact Nat.le_trans step (progressing s (s.next p) n)

private theorem read (h : Suffix s i (c :: cs)) (n : Nat) :
    Document.advance s ⟨i⟩ (n+1) = Document.advance s ⟨i+c.utf8Size⟩ (n+1-units c) := by
  by_cases enough : units c ≤ n+1
  · have eq := consumed h (n+1-units c)
    rwa [Nat.add_sub_of_le enough] at eq
  · have next : s.next ⟨i⟩ = ⟨i+c.utf8Size⟩ := by rw [String.next,h.char];rfl
    have bound : units c ≤ 2 := by unfold units; split <;> decide
    have zero : n = 0 := by omega
    have count : n+1-units c = 0 := by omega
    rw [count,zero]
    exact next

/-- The byte offset denotes the end of the prefix. Extra bytes are
    possible only after consuming the entire document. -/
def Fits (c : Cut) (base : Nat) (pos : String.Pos) :=
  ∃ pad, pos = ⟨base+width c.left+pad⟩ ∧ (pad = 0 ∨ c.right = [])

private theorem reached (xs : List Char) (h : Suffix s i xs) (n : Nat) :
    Fits (takeUnits units xs n) i (Document.advance s ⟨i⟩ n) := by
  induction xs generalizing n i with
  | nil =>
    cases n with
    | zero => exact ⟨0,rfl,.inl rfl⟩
    | succ n =>
      have le := progressing s ⟨i⟩ (n+1)
      cases got : Document.advance s ⟨i⟩ (n+1) with
      | mk off =>
        rw [got] at le
        exact ⟨off-i,congrArg String.Pos.mk (Nat.add_sub_of_le le).symm,.inr rfl⟩
  | cons c cs ih =>
    cases n with
    | zero => exact ⟨0,rfl,.inl rfl⟩
    | succ n =>
      rw [read h]
      obtain ⟨pad,eq,ok⟩ := ih h.tail (n+1-units c)
      refine ⟨pad,?_,ok⟩
      simpa [takeUnits,Cut.prepend,Nat.add_assoc] using eq

theorem reached_at (s : String) (p : Lean.Lsp.Position) :
    Fits (divide s.toList p) 0 (Document.offset (Document.fileMap s) p) := by
  let row := takeUnits lf s.toList p.line
  have h : Suffix s (width row.left) row.right := ⟨row.left,String.ext (takeUnits_join s.toList p.line),rfl⟩
  have got := reached row.right h p.character
  rw [Document.offset,Document.lineStart,start_at]
  change Fits ((takeUnits units row.right p.character).prepend row.left) 0 (Document.advance s ⟨width row.left⟩ p.character)
  simpa [Fits,Cut.prepend] using got


end Position

end ViveProofs.Diagnostics.Editor
