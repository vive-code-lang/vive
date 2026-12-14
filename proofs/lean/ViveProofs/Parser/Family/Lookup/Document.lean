-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Document
import ViveProofs.CodeColumns.Scope.Members

/-! Relate the source block consumed by the compiler to the retained
    document used by the lookup certificate. The vocabulary ends at
    the first unindented row outside a group or the end of the file. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
namespace Lookup

private def line? (path : String) (p : String × Nat) : Option Source.Line := do
  let words := Source.tokens p.1
  guard (!words.isEmpty)
  return ⟨p.2,.text words,some path,1⟩

open Codes.Lookup (sourceRows)

theorem sourceRows_subset (xs : List String) (depth) : sourceRows xs depth ⊆ xs := by
  induction xs generalizing depth with
  | nil => exact List.Subset.refl _
  | cons x xs ih =>
    rw [sourceRows]; split
    · simp
    · intro _ m
      rcases List.mem_cons.mp m with rfl|m
      · exact .head _
      · exact .tail _ (ih _ m)

def rows (path : String) (xs : List String) (first : Nat) (depth := 0) : List Source.Line :=
  ((sourceRows xs depth).zipIdx first).filterMap (line? path)

private theorem drop_pos {a : Array String} (h : pos < a.size) :
    a.toList.drop pos = a[pos] :: a.toList.drop (pos+1) := by
  simpa using (List.drop_eq_getElem_cons (l:=a.toList) h)

theorem members_eq (path : String) (lines : Array String) (pos : Nat) (acc : Array Source.Line) (depth := 0) :
    (members path lines pos acc depth).toList = acc.toList ++ rows path (lines.toList.drop pos) (pos+1) depth := by
  rw [members]
  split
  · rename_i h
    rw [drop_pos h]
    dsimp only
    change (if depth == 0 && Codes.Lookup.boundary lines[pos] then acc else _).toList = _
    by_cases stop : depth == 0 && Codes.Lookup.boundary lines[pos]
    · simp [stop,rows,sourceRows]
    · rw [if_neg stop,members_eq _ _ _ _ _]
      by_cases blank : (Source.tokens lines[pos]).isEmpty
      all_goals simp [rows,stop,line?,blank,guard,sourceRows]
  · rename_i past
    have empty : lines.toList.drop pos = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt past)
    simp [empty,rows,sourceRows]
termination_by lines.size-pos

theorem rows_filled (hit : row ∈ rows path xs first) : row.words ≠ [] := by
  obtain ⟨⟨text,n⟩,_,read⟩ := List.mem_filterMap.mp hit
  unfold line? at read
  cases words : Source.tokens text with
  | nil => simp [words,guard] at read; contradiction
  | cons x xs => simp [words] at read; cases read; exact List.cons_ne_nil _ _

def block (path : String) (lines : Array String) (pos : Nat) : Source.Declaration :=
  let words := Vive.Surface.Frame.Codes.namedMacro (Source.catalogTokens lines[pos]!.toSubstring)
  {exported:=Source.RowHead.begins lines[pos]!.toSubstring ["pub"],header:=⟨pos+1,.text words,some path,1⟩,
   body:=Vive.Surface.Frame.CodeColumns.complete (Vive.Surface.Frame.CodeColumns.annotate
     (Source.Headers.catalogDeclaration (Source.catalog words) ⟨pos+1,.text words,some path,1⟩
       (rows path (lines.toList.drop (pos+1)) (pos+2)).toArray).body)}

theorem capture_eq : capture path lines pos (Vive.Surface.Frame.Codes.namedMacro (Source.catalogTokens lines[pos]!.toSubstring)) = block path lines pos := by
  have eq : members path lines (pos+1) #[] = (rows path (lines.toList.drop (pos+1)) (pos+2)).toArray := by
    simpa using congrArg List.toArray (members_eq path lines (pos+1) #[])
  unfold capture block vocabulary
  dsimp only
  rw [eq]
  cases Source.catalog (Vive.Surface.Frame.Codes.namedMacro (Source.catalogTokens lines[pos]!.toSubstring)) <;> rfl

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
    (hit : row ∈ (Vive.Surface.Frame.CodeColumns.annotate src).toList) : row.words ≠ [] := by
  unfold Vive.Surface.Frame.CodeColumns.annotate at hit
  split at hit <;> try exact all row hit
  dsimp only at hit
  split at hit <;> try exact all row hit
  obtain ⟨i,at_⟩ := List.getElem?_of_mem hit
  rw [Array.getElem?_toList,Array.getElem?_modify] at at_
  split at at_
  · obtain ⟨original,read,rfl⟩ := Option.map_eq_some'.mp at_
    exact List.cons_ne_nil _ _
  · exact all _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))

theorem catalog_filled (orig : ∀ row ∈ body.toList, row.words ≠ [])
    (hit : row ∈ (Source.Headers.catalogRows header schema body).toList) : row.words ≠ [] := by
  unfold Source.Headers.catalogRows at hit
  split at hit
  · exact orig _ hit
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

/-- A member retains the first site and the ordered words of
    contiguous, nonempty physical rows from the catalog. -/
def Grouped (xs : List Source.Line) (r : Source.Line) :=
  ∃ first more, List.IsInfix (first :: more) xs ∧
    (r.file,r.number,r.column) = (first.file,first.number,first.column) ∧
    r.words = first.words ++ more.flatMap (·.words)

private theorem Grouped.one (hit : r ∈ xs) : Grouped xs r := by
  obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp hit
  exact ⟨r,[],⟨l,t,by simp⟩,by simp⟩

private theorem Grouped.extend (h : Grouped xs r) (inc : List.IsSuffix xs ys) : Grouped ys r := by
  obtain ⟨a,more,part,same⟩ := h
  exact ⟨a,more,part.trans inc.isInfix,same⟩

private theorem gathered (mem : r ∈ (Source.Headers.gatherMembers xs acc).toList) :
    r ∈ acc.toList ∨ Grouped xs r := by
  cases xs with
  | nil => rw [Source.Headers.gatherMembers] at mem; exact .inl mem
  | cons x xs =>
    rw [Source.Headers.gatherMembers] at mem
    have tail := List.suffix_cons x xs
    split at mem
    · rcases gathered mem with old | next
      · simp only [Array.push_toList,List.mem_append,List.mem_singleton] at old
        rcases old with old|rfl
        · exact .inl old
        · exact .inr (Grouped.one (.head _))
      · exact .inr (next.extend tail)
    · rcases gathered mem with old | next
      · simp only [Array.push_toList,List.mem_append,List.mem_singleton] at old
        rcases old with old|rfl
        · exact .inl old
        · have start (n) : List.IsPrefix (x :: xs.take n) (x::xs) :=
            ⟨xs.drop n,by simp⟩
          exact .inr ⟨x,_,(start _).isInfix,rfl,rfl⟩
      · exact .inr (next.extend ((List.drop_suffix _ _).trans tail))
termination_by xs.length

theorem joined (hit : r ∈ (Source.Headers.joinedMembers body).toList) : Grouped body.toList r := by
  unfold Source.Headers.joinedMembers at hit
  split at hit
  · exact (gathered hit).resolve_left (by simp)
  · exact Grouped.one hit

private theorem selected_filled {body : Array Source.Line}
    (orig : ∀ row ∈ body.toList, row.words ≠ [])
    (hit : row ∈ (Source.Headers.catalogDeclaration form h body).body.toList) : row.words ≠ [] := by
  have mapped : ∀ r ∈ ((Source.Headers.joinedMembers body).map Source.Headers.memberRow).toList, r.words ≠ [] := by
    simp only [Array.toList_map,List.forall_mem_map]
    intro r m
    obtain ⟨first,_,inside,_,eq⟩ := joined m
    exact member_filled r (by simp [eq,orig first (inside.subset (.head _))])
  cases form with
  | row opts first rest =>
    simp [Source.Headers.catalogDeclaration] at hit
    subst row
    exact member_filled _ (List.cons_ne_nil _ _)
  | layout opts schema => exact catalog_filled mapped hit

theorem block_filled (hit : row ∈ (block path lines pos).body.toList) : row.words ≠ [] := by
  simp only [block] at hit
  refine complete_filled ?_ hit
  intro _ mem
  refine capture_filled ?_ mem
  intro _ h
  exact selected_filled (fun _ r => rows_filled r) h

theorem document_eq (live : pos < (text.splitOn "\n").length) :
    block path (text.splitOn "\n").toArray pos = Codes.Lookup.document path text pos := by
  unfold block Codes.Lookup.document rows line?
  dsimp only
  rw [getElem!_pos (text.splitOn "\n") pos live,getElem!_pos (text.splitOn "\n").toArray pos (by simpa)]
  rfl

end Lookup

end ViveProofs.Parser.Family
