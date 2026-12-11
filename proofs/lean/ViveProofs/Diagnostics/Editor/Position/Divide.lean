-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Lines

/-! The client position splits the original scalars by line feeds and then by UTF-16 units. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

structure Cut where
  left : List Char
  right : List Char

def Cut.prepend (xs : List Char) (c : Cut) : Cut := ⟨xs ++ c.left,c.right⟩

/-- Consume the shortest prefix that reaches the requested count, or
    all remaining scalars if that count lies beyond the input. -/
def takeUnits (weight : Char → Nat) : List Char → Nat → Cut
  | text, 0 => ⟨[],text⟩
  | [], _+1 => ⟨[],[]⟩
  | c :: cs, n+1 => (takeUnits weight cs (n+1 - weight c)).prepend [c]

def lf (c : Char) := if c = '\n' then 1 else 0

def divide (text : List Char) (p : Lean.Lsp.Position) : Cut :=
  let line := takeUnits lf text p.line
  (takeUnits units line.right p.character).prepend line.left

theorem takeUnits_join (xs) (n) : xs = (takeUnits f xs n).left ++ (takeUnits f xs n).right := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons c cs ih => cases n with
    | zero => rfl
    | succ n => exact congrArg (List.cons c) (ih _)

theorem divide_join xs p : xs = (divide xs p).left ++ (divide xs p).right := by
  simp only [divide,Cut.prepend,List.append_assoc,←takeUnits_join]

open Vive.Source.Encoding (Offset Wide)
open Text.Coordinates (count advance lines)

private def startAt (xs : List Char) (p : Offset) (n : Nat) :=
  ((p :: lines id p xs)[n]?).getD (advance p xs)

private theorem line (xs : List Char) (p : Offset) (n : Nat) :
    startAt xs p n = advance p (takeUnits lf xs n).left := by
  induction xs generalizing p n with
  | nil => cases n <;> simp [startAt,lines,takeUnits]
  | cons c cs ih =>
    cases n with
    | zero => simp [startAt,takeUnits]
    | succ n =>
      by_cases h : c = '\n'
      · simpa [startAt,lines,takeUnits,Cut.prepend,lf,h] using ih (Wide.mk p c).after n
      · simpa [startAt,lines,takeUnits,Cut.prepend,lf,h] using ih (Wide.mk p c).after (n+1)

private theorem sentinel (xs : List Offset) (p : Offset) (n : Nat) :
    ((xs ++ [p])[n]?).getD p = xs[n]?.getD p := by
  induction xs generalizing n with
  | nil => cases n <;> simp
  | cons c cs ih => cases n with | zero => rfl | succ n => exact ih _

theorem start_at (s : String) (n : Nat) :
    (Document.fileMap s).origin n = count (takeUnits lf s.toList n).left := by
  have end_ : (Document.fileMap s).positions.back?.getD default = count s.toList := by
    rw [←Array.getLast?_toList,fileMap,indexed,List.getLast?_append]
    simp
  rw [FileMap.origin,end_,←Array.getElem?_toList,fileMap,indexed,sentinel]
  simpa only [startAt,Text.Coordinates.advance_zero] using line s.toList default n

end Position
end ViveProofs.Diagnostics.Editor
