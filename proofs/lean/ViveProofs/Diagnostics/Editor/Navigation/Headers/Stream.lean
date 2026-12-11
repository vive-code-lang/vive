-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Document

/-! The indexed scan sees the same ordered sequence as flattening the remaining lexical rows. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)

def rows (d : Document) (row : Nat) := (d.rows.toList.drop row).flatMap Array.toList

/-- The unconsumed lexical stream at a cursor in the editor's row index. -/
def rest (d : Document) (row index : Nat) := (d.row (row+1)).toList.drop index ++ rows d (row+1)

theorem empty (h : d.rows.size ≤ row) : rest d row index = [] := by
  have no : d.rows[row]? = none := Array.getElem?_eq_none h
  have tail : d.rows.toList.drop (row+1) = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_succ_of_le h)
  simp [rest,rows,Document.row,no,tail]

theorem first (d : Document) (row : Nat) : rest d row 0 = rows d row := by
  unfold rest rows
  by_cases h : row < d.rows.size
  · rw [List.drop_eq_getElem_cons (l := d.rows.toList) (i := row) (by simpa using h)]
    simp [Document.row,h]
  · have no : d.rows[row]? = none := Array.getElem?_eq_none (by omega)
    have tail : d.rows.toList.length ≤ row := by simpa using Nat.le_of_not_gt h
    simp [Document.row,no,List.drop_eq_nil_of_le tail,List.drop_eq_nil_of_le (Nat.le_succ_of_le tail)]

theorem advance {d : Document} (no : (d.row (row+1)).size ≤ index) : rest d row index = rest d (row+1) 0 := by
  rw [first,rest,List.drop_eq_nil_of_le (by simpa using no)]
  rfl

theorem take {d : Document} (h : index < (d.row (row+1)).size) :
    rest d row index = (d.row (row+1))[index] :: rest d row (index+1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
