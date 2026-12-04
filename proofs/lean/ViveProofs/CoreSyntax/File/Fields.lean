-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.Text.Split

/-! The physical stream visits every LF-delimited field except
    a final empty field. Each visited slice includes exactly the
    characters of its field, in the same order. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row all)
open Text (Suffix Delimited)

def visitedFields : List String → List String
  | [] => []
  | x::xs => if x = "" ∧ xs = [] then [] else x :: visitedFields xs

theorem visited_fields_iff {i : Nat} :
    (visitedFields xs)[i]? = some x ↔ xs[i]? = some x ∧ (x ≠ "" ∨ xs[i+1]? ≠ none) := by
  induction xs generalizing i with
  | nil => simp [visitedFields]
  | cons s xs ih =>
    rw [visitedFields]
    by_cases empty : s = "" ∧ xs = []
    · obtain ⟨rfl,rfl⟩ := empty
      cases i <;> simp; exact Eq.symm
    rw [if_neg empty]
    cases i with
    | zero => cases xs <;> simp_all; rintro rfl; exact empty
    | succ i => exact ih

private theorem split (h : Stream s c chars rows stop) (start : Suffix s c.byte chars) :
    ∃ fs, Delimited '\n' chars fs ∧ rows.map (fun r => r.slice.toString) = visitedFields fs := by
  induction h with
  | done => exact ⟨[""],.last (by simp),rfl⟩
  | @last part c full clean =>
    have sp : Suffix s c.byte (part ++ []) := by simpa
    have text : (row s c part).slice.toString = String.mk part := sp.extract
    have ne : String.mk part ≠ "" := fun eq => full (congrArg String.toList eq)
    exact ⟨[String.mk part],.last clean,by simp [visitedFields,ne,text]⟩
  | @more part c tail rs stop clean next ih =>
    obtain ⟨fields,rest,rows⟩ := ih start.advance.tail
    have txt : (row s c part).slice.toString = String.mk part := start.extract
    exact ⟨String.mk part :: fields,.more clean rest,by simp [visitedFields,rest.nonempty,txt,rows]⟩

theorem all_fields (s : String) :
    (all s).toList.map (fun r => r.slice.toString) = visitedFields (s.splitOn "\n") := by
  obtain ⟨rs,stop,h⟩ := Document.exists s
  obtain ⟨fs,cut,eq⟩ := split h (Suffix.start s)
  have fields : s.splitOn "\n" = fs := (Text.splitOn_iff s '\n').mpr cut
  rwa [h.all,fields]

theorem field_iff {i : Nat} :
    (∃ r, (all s)[i]? = some r ∧ r.slice.toString = txt) ↔
      (s.splitOn "\n")[i]? = some txt ∧ (txt ≠ "" ∨ (s.splitOn "\n")[i+1]? ≠ none) := by
  rw [←visited_fields_iff,←all_fields]; simp

theorem field {i : Nat} (h : (all s)[i]? = some r) : (s.splitOn "\n")[i]? = some r.slice.toString :=
  (field_iff.mp ⟨r,h,rfl⟩).1

end ViveProofs.CoreSyntax.File
