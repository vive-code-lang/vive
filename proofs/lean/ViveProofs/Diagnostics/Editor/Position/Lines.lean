-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Map

/-! A logical line begins at exactly the source prefix ending at its preceding line feed. -/
namespace ViveProofs.Diagnostics.Editor.Position
open Vive.Editor
open Vive.Source.Encoding (Offset Wide)
open Text.Coordinates (count advance lines)

theorem lines_append (p : Offset) (xs ys : List Char) :
    lines id p (xs ++ ys) = lines id p xs ++ lines id (advance p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,lines,Text.Coordinates.advance_cons,ih]
    split <;> rfl

theorem length (p : Offset) (xs : List Char) : (lines id p xs).length = xs.count '\n' := by
  induction xs generalizing p with
  | nil => rfl
  | cons c cs ih => by_cases eq : c = '\n' <;> simp [lines,ih,eq,List.count_cons]

def Boundary (before : List Char) := before = [] ∨ ∃ start, before = start ++ ['\n']

theorem beginning (first : Boundary before) (copy : text.toList = before ++ cs) :
    (indexed text)[before.count '\n']? = some (count before) := by
  rcases first with rfl|⟨initial,rfl⟩
  · simp [indexed];rfl
  · change text.data = initial ++ ['\n'] ++ cs at copy
    simp [indexed,copy,lines_append,lines,length,List.append_assoc,Wide.after,count]

theorem lineStart {text : String} (first : Boundary before) (copy : text.toList = before ++ cs) :
    (Document.fileMap text).positions[before.count '\n']? = some (count before) := by
  rw [←Array.getElem?_toList,fileMap]
  exact beginning first copy

theorem lineOrigin (start : Boundary rows) (copy : text.toList = rows ++ cs) :
    (Document.fileMap text).origin (rows.count '\n') = count rows := by
  simp only [FileMap.origin,lineStart start copy,Option.getD_some]

end ViveProofs.Diagnostics.Editor.Position
