-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Map

/-! The LSP encoding counts one UTF-16 unit for a BMP scalar and two for a supplementary scalar. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

def units (c : Char) := if c.val ≤ 0xffff then 1 else 2

def width16 (chars : List Char) := (chars.map units).sum

theorem size (c : Char) : c.utf16Size.toNat = units c := by
  unfold units Char.utf16Size
  split <;> rfl

private def count16 (s : String) : Nat → String.Pos → Nat → Nat
  | 0, _, prev => prev
  | cp+1, pos, prev => count16 s cp (s.next pos) (prev + (s.get pos).utf16Size.toNat)

private theorem count_eq (s : String) (n : Nat) (pos : String.Pos) :
    s.codepointPosToUtf16PosFrom n pos = count16 s n pos 0 := by
  unfold String.codepointPosToUtf16PosFrom
  generalize 0 = a
  induction n generalizing a pos with
  | zero => rfl
  | succ n ih => exact ih (s.next pos) (a + (s.get pos).utf16Size.toNat)

private theorem count (prefix_ : List Char) (h : Suffix text i (prefix_ ++ tail)) (prev : Nat) :
    count16 text prefix_.length ⟨i⟩ prev = prev + width16 prefix_ := by
  induction prefix_ generalizing i prev with
  | nil => simp [count16,width16]
  | cons c cs ih =>
    have head := h.char
    have next : text.next ⟨i⟩ = ⟨i+c.utf8Size⟩ := String.Pos.ext h.next
    rw [List.length_cons,count16,head,next,ih h.tail,size]
    simp [width16,Nat.add_assoc]

theorem offset (chars : List Char) (h : Suffix text i (chars ++ tail)) :
    text.codepointPosToUtf16PosFrom chars.length ⟨i⟩ = width16 chars := by rw [count_eq,count chars h,Nat.zero_add]

private def start (map : Lean.FileMap) (line : Nat) :=
  if h : line < map.positions.size then map.positions[line] else if map.positions.isEmpty then 0 else map.positions.back!

theorem atLine {line : Nat} {map : Lean.FileMap} (placed : map.positions[line]? = some pos) :
    map.leanPosToLspPos ⟨line+1,column⟩ = ⟨line,map.source.codepointPosToUtf16PosFrom column pos⟩ := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp placed
  change Lean.Lsp.Position.mk line (map.source.codepointPosToUtf16PosFrom column (start map line)) = _
  simp [start,bound,eq]

end Position

end ViveProofs.Diagnostics.Editor
