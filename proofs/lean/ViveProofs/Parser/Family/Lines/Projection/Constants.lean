-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Lookup
import ViveProofs.CodeColumns.Scope.Qualification
import ViveProofs.Text.Trim
import ViveProofs.Text.Pattern
import ViveProofs.Text.Suffix

/-! A completed column declaration copies its names and values
    from complete fields or their prefixes and suffixes. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Surface.Frame.CodeColumns (constants interleave completeCells complete labeledDefault splitCell)

def Raw (rows : Array Line) := ∀ x ∈ rows.toList, Written x.words

private def Fields (xs : List (String × Option String)) :=
  ∀ p ∈ xs, Single p.1 ∧ ∀ v, p.2 = some v → Single v

private theorem rest (ok : Single s) (n : Nat) : Single (s.drop n) := by
  change '\n' ∉ (s.drop n).data
  rw [Text.drop_eq]
  exact fun m => ok (List.mem_of_mem_drop m)

private theorem left (ok : Single s) (p) : Single (s.takeWhile p) := by
  rw [Text.takeWhile]
  intro m
  apply ok
  rw [←List.takeWhile_append_dropWhile (l:=s.toList) (p:=p)]
  exact List.mem_append_left _ m

private theorem cols (data : Written xs) : Fields (constants xs) := by
  fun_induction constants xs <;> rw [constants] <;> try assumption
  · simp [Fields]
  · obtain ⟨key,_,value,tail⟩ : Single _ ∧ Single _ ∧ Single _ ∧ Written _ := by simpa [Written] using data
    unfold Fields
    rw [List.forall_mem_cons]
    exact ⟨⟨key,by simpa using value⟩,by apply_assumption; exact tail⟩
  · obtain ⟨one,tail⟩ := List.forall_mem_cons.mp data
    unfold Fields
    refine List.forall_mem_cons.mpr ⟨⟨left one _,?_⟩,by apply_assumption; exact tail⟩
    intro v eq
    split at eq
    · contradiction
    · cases eq; exact rest one _

private theorem split_cell (ok : Single source) : Written (splitCell source) := by
  unfold splitCell
  dsimp only
  split
  · simpa [Written] using ok
  split
  · simpa [Written] using ok
  · rw [Written,List.forall_mem_cons]
    refine ⟨(left ok _).append (by decide : Single ":"),?_⟩
    simpa using rest ok _

private theorem split_cells {cells : List String} (h : Written cells) : Written (cells.flatMap splitCell) := by
  intro word hit
  obtain ⟨src,at_,has⟩ := List.mem_flatMap.mp hit
  exact split_cell (h _ at_) word has

private theorem merged (h : Fields ps) (valid : Written xs) :
    Written (interleave (ps.map labeledDefault) xs) := by
  induction ps generalizing xs with
  | nil => exact valid
  | cons x ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons]
    cases e : x.2 with
    | some v =>
      have fallback : Written (v :: interleave (ps.map labeledDefault) xs) :=
        List.forall_mem_cons.mpr ⟨head.2 _ e,ih tail valid⟩
      simp only [labeledDefault, e, Option.map_some]
      cases xs with
      | nil => exact fallback
      | cons key xs =>
        cases xs with
        | nil => exact fallback
        | cons value more =>
          change Written (if key == x.1.takeWhile (· != ':') ++ ":" then
            value :: interleave (ps.map labeledDefault) more else
            v :: interleave (ps.map labeledDefault) (key :: value :: more))
          split
          · obtain ⟨_,rest⟩ := List.forall_mem_cons.mp valid
            obtain ⟨chosen,tail'⟩ := List.forall_mem_cons.mp rest
            exact List.forall_mem_cons.mpr ⟨chosen,ih tail tail'⟩
          · exact fallback
    | none =>
      simp only [labeledDefault, e, Option.map_none]
      cases xs with
      | nil => simp [interleave,Written]
      | cons y ys =>
        obtain ⟨first,more⟩ := List.forall_mem_cons.mp valid
        exact List.forall_mem_cons.mpr ⟨first,ih tail more⟩

private theorem cells (h : Raw rows) : Raw (completeCells rows) := by
  intro x mem
  unfold completeCells at mem
  split at mem
  next fields found =>
    split at mem
    · obtain ⟨src,idx,words⟩ := Option.map_eq_some.mp found
      have data := h _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? idx))
      rw [words] at data
      have names := cols (List.forall_mem_cons.mp data).2
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
      have live : i < rows.size := by simpa using hi
      have given := h _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))
      rw [Array.getElem_mapIdx]
      split
      · change Written ("columns" :: (constants fields).map Prod.fst)
        unfold Written
        rw [List.forall_mem_cons]
        refine ⟨(by decide : Single "columns"),?_⟩
        intro v seen
        obtain ⟨_,hit,rfl⟩ := List.mem_map.mp seen
        exact (names _ hit).1
      split
      next key vals eq =>
        rw [eq] at given
        obtain ⟨one,more⟩ := List.forall_mem_cons.mp given
        change Written (key :: interleave ((constants fields).map labeledDefault) (vals.flatMap splitCell))
        exact List.forall_mem_cons.mpr ⟨one,merged names (split_cells more)⟩
      next => exact given
    · exact h _ mem
  next => exact h _ mem

theorem expandedMembers (h : Raw rows) : Raw (Vive.Surface.Frame.CodeColumns.expandMembers rows) := by
  intro child member
  obtain ⟨parent,fromRow,proof⟩ := ViveProofs.CodeColumns.Members.expanded member
  exact fun w found => h parent fromRow w (proof.tokens w found)

theorem fill (h : Raw rows) : Raw (complete rows) := cells (expandedMembers h)

open Vive.Surface.Frame (ColumnTypes)

private theorem encoding (e : Vive.Surface.Frame.CodeColumns.Encoding) : Single (CodeColumns.typeName e) := by
  cases e with
  | bytes => decide
  | unsigned w => cases w <;> decide
  | floating p => cases p <;> decide

private theorem type_spelling (h : (Vive.Surface.Frame.CodeColumns.storage ty).1 = CodeColumns.typeName e) :
    Single ty := by
  unfold Vive.Surface.Frame.CodeColumns.storage at h
  split at h
  · rename_i width tail split_
    dsimp only at h
    split at h
    · rename_i valid
      simp only [Bool.and_eq_true] at valid
      have suffix := (Text.endsWith_dropRight tail ">").mp valid.1.2
      have family := name ((Grammar.Lexical.name_iff _).mp valid.2)
      have end_ : Single tail := by
        change '\n' ∉ tail.toList
        rw [suffix]
        exact List.not_mem_append family (by decide)
      rw [Text.Pattern.two split_]
      exact ((h.symm ▸ encoding e).append (by decide : Single "<")).append end_
    · dsimp only at h; exact h.symm ▸ encoding e
  · dsimp only at h; exact h.symm ▸ encoding e

private theorem selected_words (types : ColumnTypes) (src : Written xs) : Written (types.words xs) := by
  unfold ColumnTypes.words
  split <;> try exact src
  split <;> try exact src
  refine List.forall_mem_cons.mpr ⟨by decide,?_⟩
  intro x mem
  obtain ⟨⟨k,v⟩,at_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨key,value⟩ := cols (List.forall_mem_cons.mp src).2 _ at_
  let typed := if k.contains ':' then k else (types[k]?.map Subtype.val).getD (k ++ ":")
  have field : Single typed := by
    unfold typed
    split
    · exact key
    cases types[k]? with
    | none => exact key.append (by decide : Single ":")
    | some t =>
      obtain ⟨site,col,read⟩ := t.property
      obtain ⟨key,ty,split_,enc,label,_⟩ := (CodeColumns.field_iff ..).mp read
      change Single t.val
      rw [Text.Pattern.two split_]
      exact ((name label).append (by decide : Single ":")).append (type_spelling enc)
  cases v with
  | none => exact field
  | some v => exact (field.append (by decide : Single "=")).append (value v rfl)

theorem annotated (src : Raw rows) : Raw (ColumnTypes.annotate types rows) := by
  unfold ColumnTypes.annotate
  split <;> try exact src
  intro r mem
  obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
  rw [Array.getElem?_toList,Array.getElem?_modify] at at_
  split at at_
  · obtain ⟨old,hit,rfl⟩ := Option.map_eq_some'.mp at_
    exact selected_words types (src old (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)))
  · exact src r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))

theorem captured (src : Raw rows) : Raw (ColumnTypes.capture types rows) := by
  unfold ColumnTypes.capture
  split <;> try exact src
  split <;> first | exact src | exact annotated src

end Projection

end Lines

end ViveProofs.Parser.Family
