-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Map

/-! The byte position at a logical line number agrees with the source prefix ending at its preceding line feed. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

theorem breaks_append (i : Nat) (xs ys : List Char) :
    breaks i (xs ++ ys) = breaks i xs ++ breaks (i + width xs) ys := by
  induction xs generalizing i with
  | nil => simp [breaks]
  | cons x xs ih =>
    by_cases eq : x = '\n'
    · subst x; simp [breaks,ih,Nat.add_assoc,show '\n'.utf8Size = 1 by decide]
    · simp [breaks,eq,ih,Nat.add_assoc]

theorem length (i : Nat) (xs : List Char) : (breaks i xs).length = xs.count '\n' := by
  induction xs generalizing i with
  | nil => rfl
  | cons c cs ih => by_cases eq : c = '\n' <;> simp [breaks,ih,eq,List.count_cons]

def Boundary (before : List Char) := before = [] ∨ ∃ start, before = start ++ ['\n']

theorem beginning (first : Boundary before) (copy : text.toList = before ++ cs) :
    (indexed text)[before.count '\n']? = some ⟨width before⟩ := by
  rcases first with rfl|⟨initial,rfl⟩
  · simp [indexed]
  · change text.data = initial ++ ['\n'] ++ cs at copy
    simp [indexed,copy,breaks_append,breaks,length,List.append_assoc,show '\n'.utf8Size = 1 by decide]

theorem lineStart {text : String} (first : Boundary before) (copy : text.toList = before ++ cs) :
    (Document.fileMap text).positions[before.count '\n']? = some ⟨width before⟩ := by
  rw [←Array.getElem?_toList,fileMap]
  exact beginning first copy

end Position

end ViveProofs.Diagnostics.Editor
