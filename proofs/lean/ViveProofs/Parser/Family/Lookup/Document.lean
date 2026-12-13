-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Document
import ViveProofs.CodeColumns.Scope.Members

/-! Relate the source block consumed by the compiler to the retained
    document used by the lookup certificate. The vocabulary ends at
    the first unindented closing row or the end of the file. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame (ColumnTypes)
open Vive.Core.Result (bind_ok)
namespace Lookup

private def line? (path : String) (p : String × Nat) : Option Source.Line := do
  let words := Source.tokens p.1
  guard (!words.isEmpty)
  return ⟨p.2,.text words,some path,1⟩

def rows (path : String) (xs : List String) (first : Nat) (layout := false) : List Source.Line :=
  ((xs.takeWhile (!Codes.Lookup.boundary layout ·)).zipIdx first).filterMap (line? path)

private theorem drop_pos {a : Array String} (h : pos < a.size) :
    a.toList.drop pos = a[pos] :: a.toList.drop (pos+1) := by
  simpa using (List.drop_eq_getElem_cons (l:=a.toList) h)

theorem members_eq (path : String) (lines : Array String) (pos : Nat) (acc : Array Source.Line) (layout : Bool) :
    (members path lines pos acc layout).toList = acc.toList ++ rows path (lines.toList.drop pos) (pos+1) layout := by
  rw [members]
  split
  · rename_i h
    rw [drop_pos h]
    dsimp only
    change (if Codes.Lookup.boundary layout lines[pos] then acc else _).toList = _
    by_cases stop : Codes.Lookup.boundary layout lines[pos]
    · simp [stop,rows]
    · rw [if_neg stop,members_eq]
      by_cases blank : (Source.tokens lines[pos]).isEmpty
      all_goals simp [rows,stop,line?,blank,guard]
  · rename_i past
    have empty : lines.toList.drop pos = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt past)
    simp [empty,rows]
termination_by lines.size-pos

theorem rows_filled (hit : row ∈ rows path xs first layout) : row.words ≠ [] := by
  obtain ⟨⟨text,n⟩,_,read⟩ := List.mem_filterMap.mp hit
  unfold line? at read
  cases words : Source.tokens text with
  | nil => simp [words,guard] at read; contradiction
  | cons x xs => simp [words] at read; cases read; exact List.cons_ne_nil _ _

def block (path : String) (lines : Array String) (pos : Nat)
    (types : Thunk ColumnTypes := Thunk.mk fun _ => ColumnTypes.preceding lines pos) : Source.Declaration :=
  let words := Vive.Surface.Frame.Codes.namedMacro (Source.catalogWords lines[pos]!.toSubstring)
  {exported:=Source.RowHead.begins lines[pos]!.toSubstring ["pub"],header:=⟨pos+1,.text words,some path,1⟩,
   body:=Vive.Surface.Frame.CodeColumns.complete (ColumnTypes.capture types
     (vocabulary path pos words fun layout => (rows path (lines.toList.drop (pos+1)) (pos+2) layout).toArray))}

theorem capture_eq : capture path lines pos (Vive.Surface.Frame.Codes.namedMacro (Source.catalogWords lines[pos]!.toSubstring)) types = block path lines pos types := by
  have eq : (fun layout => members path lines (pos+1) #[] layout) =
      (fun layout => (rows path (lines.toList.drop (pos+1)) (pos+2) layout).toArray) := by
    funext layout
    simpa using congrArg List.toArray (members_eq path lines (pos+1) #[] layout)
  unfold capture block
  dsimp only
  rw [eq]

private theorem cells_filled {src : Array Source.Line}
    (all : ∀ row ∈ src.toList, row.words ≠ [])
    (hit : row ∈ (Vive.Surface.Frame.CodeColumns.completeCells src).toList) : row.words ≠ [] := by
  unfold Vive.Surface.Frame.CodeColumns.completeCells at hit
  split at hit <;> try exact all row hit
  split at hit <;> try exact all row hit
  dsimp only at hit
  obtain ⟨i,at_⟩ := List.getElem?_of_mem hit
  rw [Array.getElem?_toList,Array.getElem?_mapIdx] at at_
  obtain ⟨original,read,rfl⟩ := Option.map_eq_some'.mp at_
  split
  · exact List.cons_ne_nil _ _
  · split
    · exact List.cons_ne_nil _ _
    · exact all _ (List.mem_of_getElem? (by simpa using read))

private theorem complete_filled {src : Array Source.Line}
    (all : ∀ row ∈ src.toList, row.words ≠ [])
    (hit : row ∈ (Vive.Surface.Frame.CodeColumns.complete src).toList) : row.words ≠ [] := by
  refine cells_filled ?_ hit
  intro child member
  obtain ⟨parent,fromRow,proof⟩ := ViveProofs.CodeColumns.Members.expanded member
  exact proof.filled (all parent fromRow)

private theorem capture_filled {src : Array Source.Line}
    (all : ∀ row ∈ src.toList, row.words ≠ [])
    (hit : row ∈ (ColumnTypes.capture types src).toList) : row.words ≠ [] := by
  unfold ColumnTypes.capture at hit
  split at hit <;> try exact all row hit
  split at hit <;> try exact all row hit
  unfold ColumnTypes.annotate at hit
  split at hit <;> try exact all row hit
  obtain ⟨i,at_⟩ := List.getElem?_of_mem hit
  rw [Array.getElem?_toList,Array.getElem?_modify] at at_
  split at at_
  · obtain ⟨original,read,rfl⟩ := Option.map_eq_some'.mp at_
    have old := all original (Array.mem_toList_iff.mpr (Array.mem_of_getElem? read))
    change types.get.words original.words ≠ []
    unfold ColumnTypes.words
    split <;> try exact old
    split <;> first | exact old | exact List.cons_ne_nil _ _
  · exact all _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))

theorem catalog_filled (orig : ∀ row ∈ body.toList, row.words ≠ [])
    (hit : row ∈ (Source.Headers.catalogRows header schema body).toList) : row.words ≠ [] := by
  unfold Source.Headers.catalogRows at hit
  split at hit
  · simp only [Array.toList_flatMap,List.mem_flatMap,Array.toList_map,List.mem_map,List.toList_toArray] at hit
    obtain ⟨parent,_,item,_,rfl⟩ := hit
    exact List.cons_ne_nil _ _
  · rename_i filled
    simp only [Array.toList_append,List.mem_append,List.mem_singleton] at hit
    rcases hit with rfl | mem
    · simpa using filled
    · exact orig _ mem

private theorem member_filled (r : Source.Line) (h : r.words ≠ []) :
    (Source.Headers.memberRow r).words ≠ [] := by
  unfold Source.Headers.memberRow
  split
  · change r.words.foldr Source.Headers.assignmentWord [] ≠ []
    cases names : r.words with
    | nil => exact (h names).elim
    | cons x xs =>
      simp only [List.foldr_cons]
      cases xs.foldr Source.Headers.assignmentWord [] <;> simp [Source.Headers.assignmentWord]
      split <;> simp
  · exact h

private theorem selected_filled (orig : ∀ layout row, row ∈ (body layout).toList → row.words ≠ [])
    (hit : row ∈ (vocabulary path pos words body).toList) : row.words ≠ [] := by
  unfold vocabulary at hit
  have mapped b : ∀ r ∈ ((body b).map Source.Headers.memberRow).toList, r.words ≠ [] := by
    simp only [Array.toList_map,List.forall_mem_map]
    exact fun r m => member_filled r (orig b r m)
  cases e : Source.catalog words with
  | block => rw [e] at hit; exact mapped false _ hit
  | row opts first rest =>
    simp [e,Source.Headers.catalogDeclaration] at hit
    subst row
    exact member_filled _ (List.cons_ne_nil _ _)
  | layout opts schema =>
    rw [e] at hit
    exact catalog_filled (mapped true) hit

theorem block_filled (hit : row ∈ (block path lines pos types).body.toList) : row.words ≠ [] := by
  simp only [block] at hit
  refine complete_filled ?_ hit
  intro _ mem
  refine capture_filled ?_ mem
  intro _ h
  exact selected_filled (fun _ _ r => rows_filled r) h

theorem document_eq (live : pos < (text.splitOn "\n").length) :
    block path (text.splitOn "\n").toArray pos = Codes.Lookup.document path text pos := by
  unfold block Codes.Lookup.document rows line?
  dsimp only
  rw [getElem!_pos (text.splitOn "\n") pos live,getElem!_pos (text.splitOn "\n").toArray pos (by simpa)]
  rfl

end Lookup

end ViveProofs.Parser.Family
