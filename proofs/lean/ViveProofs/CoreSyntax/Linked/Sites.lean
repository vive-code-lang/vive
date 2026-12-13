-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs

/-! Sparse lexical call origins preserve the ordered source rows. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Line)
open Vive.Frontend (locatedLine)
open Vive.Source (Declaration)

def locatedRow (path : String) (d : Declaration) (i : Nat) (row : Vive.Source.Line) : Line :=
  {locatedLine path row with issuedIn := d.callSites.toList.reverse.lookup i}

private theorem issue (sites : List (Nat × String)) (rows : Array Line) (i : Nat) :
    (sites.foldl (fun lines (j,file) => lines.modify j fun l => {l with issuedIn := some file}) rows)[i]? =
      rows[i]?.map (fun l => {l with issuedIn := sites.reverse.lookup i <|> l.issuedIn}) := by
  rw [←List.reverse_reverse sites]
  generalize sites.reverse = ys
  induction ys with
  | nil => simp
  | cons site sites ih =>
    obtain ⟨j,file⟩ := site
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,Array.getElem?_modify,ih]
    by_cases hit : i = j
    · simp [hit,Function.comp_def]
    · have ne : (i == j) = false := by simp [hit]
      simp [ne,hit,Ne.symm hit,List.lookup]

/-- Every body row is kept in position. The last supplied lexical owner wins. -/
def locatedBody (path : String) (d : Declaration) := d.body.mapIdx (locatedRow path d)

@[simp] theorem located_at (path : String) (d : Declaration) (i : Nat) :
    (locatedBody path d)[i]? = d.body[i]?.map (locatedRow path d i) := by
  simp [locatedBody,Array.getElem?_mapIdx]

theorem ordinary_body (path : String) (d : Declaration) (src : Vive.Source.Procedure) :
    (Vive.Frontend.Inputs.ordinary path d src).body = locatedBody path d := by
  apply Array.ext_getElem?
  intro i
  rw [located_at]
  simp only [Vive.Frontend.Inputs.ordinary,←Array.foldl_toList,issue]
  simp [Function.comp_def,locatedLine]
  rfl

end ViveProofs.CoreSyntax.Linked
