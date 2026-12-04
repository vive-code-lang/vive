-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Input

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

private def startAt (xs : List Char) (pos n : Nat) := ((⟨pos⟩ :: breaks pos xs)[n]?).getD ⟨pos+width xs⟩

private theorem line (xs : List Char) (pos n : Nat) :
    startAt xs pos n = ⟨pos + width (takeUnits lf xs n).left⟩ := by
  induction xs generalizing pos n with
  | nil => cases n <;> simp [startAt,breaks,takeUnits]
  | cons c cs ih =>
    cases n with
    | zero => simp [startAt,takeUnits]
    | succ n =>
      by_cases h : c = '\n'
      · subst c
        simpa [startAt,breaks,takeUnits,Cut.prepend,lf,Nat.add_assoc,show '\n'.utf8Size = 1 from rfl] using ih (pos+1) n
      · simpa [startAt,breaks,takeUnits,Cut.prepend,lf,h,Nat.add_assoc] using ih (pos+c.utf8Size) (n+1)

private theorem sentinel (xs : List String.Pos) (p : String.Pos) (n : Nat) :
    ((xs ++ [p])[n]?).getD p = xs[n]?.getD p := by
  induction xs generalizing n with
  | nil => cases n <;> simp
  | cons c cs ih => cases n with | zero => rfl | succ n => exact ih _

theorem start_at (s : String) (n : Nat) :
    let index := (Document.fileMap s).positions
    index[n]?.getD (index.back?.getD 0) = ⟨width (takeUnits lf s.toList n).left⟩ := by
  have end_ : (Document.fileMap s).positions.back?.getD 0 = s.endPos := by simp [Document.fileMap]
  dsimp only
  rw [end_,←Array.getElem?_toList,fileMap,indexed,sentinel]
  have h := line s.toList 0 n
  simpa only [startAt,Nat.zero_add,show s.endPos = ⟨width s.toList⟩ from rfl] using h


end Position

end ViveProofs.Diagnostics.Editor
