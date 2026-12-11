-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Map
import Lean.Data.Lsp.Utf16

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

open Document (count16)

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
    rw [List.length_cons,count16,head,next,ih h.tail]
    rw [show (Document.units16 c).toNat = units c from size c]
    simp [width16,Nat.add_assoc]

theorem offset (chars : List Char) (h : Suffix text i (chars ++ tail)) :
    text.codepointPosToUtf16PosFrom chars.length ⟨i⟩ = width16 chars := by rw [count_eq,count chars h,Nat.zero_add]

private def start (map : Lean.FileMap) (line : Nat) :=
  if h : line < map.positions.size then map.positions[line] else if map.positions.isEmpty then 0 else map.positions.back!

private theorem start_eq (map : Lean.FileMap) (line : Nat) :
    Document.lineStart map line = start map line := by
  unfold Document.lineStart start
  by_cases h : line < map.positions.size
  · simp [h]
  by_cases zero : map.positions.size = 0
  · simp [Array.eq_empty_of_size_eq_zero zero]
  have last : map.positions.size - 1 < map.positions.size := by omega
  simp [h,Array.getElem?_eq_none (Nat.le_of_not_gt h),Array.isEmpty,zero,Array.back?,Array.back!,last,getElem!_pos]

/-- Equal scalar and byte counts force every character to fit in one byte.
    The fallback character at an invalid byte offset also has width one. -/
private theorem oneByte (xs : List Char) : xs.length ≤ width xs ∧
    (xs.length = width xs → ∀ i j, (String.utf8GetAux xs i j).utf8Size = 1) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,fun _ _ _ => rfl⟩
  | cons c cs ih =>
    have pos := c.utf8Size_pos
    rw [ViveProofs.Text.width_cons,List.length_cons]
    refine ⟨by omega,fun all i j => ?_⟩
    rw [String.utf8GetAux]
    split
    · omega
    · exact ih.2 (by omega) _ _

private theorem single (text : String) (ascii : text.length = text.utf8ByteSize) (i : String.Pos) :
    (text.get i).utf8Size = 1 ∧ Document.units16 (text.get i) = 1 := by
  have h : (text.get i).utf8Size = 1 := (oneByte text.toList).2 ascii 0 i
  refine ⟨h,?_⟩
  dsimp only [Char.utf8Size] at h
  unfold Document.units16
  split at h
  · rename_i low
    exact if_pos (UInt32.le_trans low (by decide +kernel))
  · split at h
    · contradiction
    · split at h <;> contradiction

private theorem count_ascii (text : String) (ascii : text.length = text.utf8ByteSize)
    (n : Nat) (pos : String.Pos) (col : Nat) : Document.count16 text n pos col = col+n := by
  induction n generalizing pos col with
  | zero => simp [Document.count16]
  | succ n ih =>
    rw [Document.count16,ih,(single text ascii pos).2]
    simp
    omega

private theorem advance_ascii (text : String) (ascii : text.length = text.utf8ByteSize) (pos : String.Pos) :
    ∀ n, Document.advance text pos n = ⟨pos.byteIdx+n⟩
  | 0 => rfl
  | 1 => by
    rw [Document.advance,String.next]
    exact String.Pos.ext (congrArg (pos.byteIdx+·) (single text ascii pos).1)
  | n+2 => by
    have step := single text ascii pos
    rw [Document.advance,step.2,if_pos (by decide +kernel),advance_ascii text ascii (text.next pos) (n+1)]
    apply String.Pos.ext
    change pos.byteIdx + (text.get pos).utf8Size + (n+1) = pos.byteIdx + (n+2)
    omega

theorem offset_eq (map : Lean.FileMap) (p : Lean.Lsp.Position) :
    Document.offset map p = Document.advance map.source (Document.lineStart map p.line) p.character := by
  simp only [Document.offset]
  split
  · rename_i ascii
    exact (advance_ascii _ (beq_iff_eq.mp ascii) _ _).symm
  · rfl

/-- The editor's position conversion agrees with the LSP codec on all
    file maps and columns, including end-of-file sites. -/
theorem pos_eq (d : Document) (line column : Nat) :
    d.pos line column = d.map.leanPosToLspPos ⟨line,column-1⟩ := by
  change _ = Lean.Lsp.Position.mk (line-1)
    (d.map.source.codepointPosToUtf16PosFrom (column-1) (start d.map (line-1)))
  simp only [Document.pos,count_eq,start_eq]
  split
  · rename_i ascii
    simp [count_ascii _ (beq_iff_eq.mp ascii)]
  · rfl

theorem bytePos_eq (d : Document) (i : String.Pos) :
    d.bytePos i = d.map.utf8PosToLspPos i := by
  simp only [Document.bytePos,pos_eq,Nat.add_sub_cancel]
  rfl

theorem atLine {line : Nat} {map : Lean.FileMap} (placed : map.positions[line]? = some pos) :
    map.leanPosToLspPos ⟨line+1,column⟩ = ⟨line,map.source.codepointPosToUtf16PosFrom column pos⟩ := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp placed
  change Lean.Lsp.Position.mk line (map.source.codepointPosToUtf16PosFrom column (start map line)) = _
  simp [start,bound,eq]

end Position

end ViveProofs.Diagnostics.Editor
