-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Schema
import ViveProofs.Parser.Family.Lines.Text
import ViveProofs.CodeColumns.Scope.Members
import ViveProofs.CodeColumns.Scope.Qualification
import ViveProofs.Text.Pattern

/-! A completed column declaration copies its names and values
    from complete fields or their prefixes and suffixes. -/
namespace ViveProofs.Parser.Family
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Surface.Frame.CodeColumns (constants defaultValue interleave completeCells complete CellInput CellInput.read splitCell)

def Raw (rows : Array Line) := ∀ x ∈ rows.toList, Written x.words

private def Fields (xs : List (String × Option String)) :=
  ∀ p ∈ xs, Single p.1 ∧ ∀ v, p.2 = some v → Single v

private theorem cols (data : Written xs) (acc : Fields out) : Fields (constants.go out xs) := by
  fun_induction constants.go out xs <;> rw [constants.go] <;> try assumption
  · simpa [Fields] using acc
  · obtain ⟨key,_,value,tail⟩ : Single _ ∧ Single _ ∧ Single _ ∧ Written _ := by simpa [Written] using data
    apply_assumption
    · exact tail
    · exact List.forall_mem_cons.mpr ⟨⟨key,by simpa using value⟩,acc⟩
  · obtain ⟨one,tail⟩ := List.forall_mem_cons.mp data
    apply_assumption
    · exact tail
    refine List.forall_mem_cons.mpr ⟨?_,acc⟩
    simp +zetaDelta only [Vive.Text.splitFirst?]
    split
    · exact ⟨one,by simp⟩
    · exact ⟨one.extract _ _,by intro _ eq; cases eq; exact one.extract _ _⟩

private theorem split_cell (ok : Single source) : Written (splitCell source) := by
  unfold splitCell
  split <;> try simpa [Written] using ok
  dsimp only
  split
  · simp only [Written,List.forall_mem_cons]
    exact ⟨ok.extract _ _,ok.extract _ _,by simp⟩
  · simpa [Written] using ok

private theorem split_cells {cells : List String} (h : Written cells) : Written (cells.flatMap splitCell) := by
  intro word hit
  obtain ⟨src,at_,has⟩ := List.mem_flatMap.mp hit
  exact split_cell (h _ at_) word has

private theorem literal (col : CellInput) (h : Single raw) : Single (col.literal raw) := by
  unfold CellInput.literal
  split
  · exact ((by decide : Single "\"").append h).append (by decide)
  · exact h

private theorem fallback (m : Single member) (h : Single raw) :
    Single (defaultValue member raw) := by
  unfold defaultValue
  split
  · exact m.takeWhile _
  · exact h

private theorem empty : Written [] := by simp [Written]

private theorem prepend (s : Single x) (acc : Written out) : Written (x :: out) :=
  List.forall_mem_cons.mpr ⟨s,acc⟩

private theorem restore (acc : Written out) (more : Written xs) : Written (out.reverseAux xs) := by
  rw [List.reverseAux_eq]
  exact Written.append (by simpa [Written] using acc) more

private theorem merged {width : Nat} (m : Single member) (h : Fields ps) (valid : Written xs) (acc : Written out) :
    Written (interleave.go member out width (ps.map CellInput.read) xs) := by
  induction ps generalizing width xs out with
  | nil => exact restore acc valid
  | cons x ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have supplied : Written ((CellInput.read x).fill member width xs) := by
      unfold CellInput.fill
      cases plan : (if width > 0 then none else (CellInput.read x).fallback) with
      | none => exact valid
      | some entry =>
        split at plan <;> try contradiction
        obtain ⟨v,found,rfl⟩ := Option.map_eq_some.mp plan
        dsimp only
        split
        · exact fun w hw => valid w (List.mem_of_mem_tail hw)
        · exact prepend (fallback m (head.2 _ found)) valid
    rw [List.map_cons]
    unfold interleave.go
    cases cells : (CellInput.read x).fill member width xs with
    | nil => simpa [Written] using acc
    | cons v rest =>
      rw [cells] at supplied
      obtain ⟨first,more⟩ := List.forall_mem_cons.mp supplied
      exact ih tail more (prepend (literal _ first) acc)

open Vive.Surface.Frame.CodeColumns (groupParts groupInput)

private theorem grouped {pending : Option String} (name : Single key) (src : Written xs)
    (valid : Written pending.toList) (acc : Written out) :
    Written (groupParts.go key out pending xs) := by
  induction xs generalizing pending out with
  | nil =>
    rw [groupParts.go]
    exact restore acc valid
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.forall_mem_cons.mp src
    cases pending with
    | none =>
      rw [groupParts.go]
      split
      · exact ih hxs (prepend hx empty) acc
      · exact ih hxs valid (prepend hx acc)
    | some front =>
      simp [Written] at valid
      rw [groupParts.go]
      split
      · exact ih hxs empty (prepend (valid.append hx) acc)
      · refine ih hxs ?_ acc
        simp [Written]
        apply (valid.append (by decide : Single " ")).append
        split
        · exact ((by decide : Single "\"").append name).append (by decide)
        · exact hx

private theorem group_input (parts : Bool) (key : Single member) (src : Written xs) :
    Written (groupInput parts member xs) := by
  unfold groupInput
  split
  · exact grouped (key.takeWhile _) src empty empty
  · exact src


private theorem cells (h : Raw rows) : Raw (completeCells rows) := by
  intro x mem
  unfold completeCells at mem
  split at mem
  next fields found =>
    split at mem
    · obtain ⟨src,idx,words⟩ := Option.map_eq_some.mp found
      have data := h _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? idx))
      rw [words] at data
      have names : Fields (constants fields) := cols (List.forall_mem_cons.mp data).2 (by simp [Fields])
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
      have live : i < rows.size := by simpa using hi
      have given := h _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))
      rw [Array.getElem_mapIdx]
      split
      · change Written ("columns" :: (constants fields).map Prod.fst)
        refine prepend (by decide : Single "columns") ?_
        intro v seen
        obtain ⟨_,hit,rfl⟩ := List.mem_map.mp seen
        exact (names _ hit).1
      split
      next key vals eq =>
        rw [eq] at given
        obtain ⟨one,more⟩ := List.forall_mem_cons.mp given
        have parts := group_input (((constants fields).map CellInput.read).any (·.bytes)) one more
        dsimp only
        refine prepend one ?_
        exact merged one names (split_cells parts) empty
      next => exact given
    · exact h _ mem
  next => exact h _ mem

theorem expandedMembers (h : Raw rows) : Raw (Vive.Surface.Frame.CodeColumns.expandMembers rows) := by
  intro child member
  obtain ⟨parent,fromRow,proof⟩ := ViveProofs.CodeColumns.Members.expanded member
  exact fun w found => h parent fromRow w (proof.tokens w found)

theorem fill (h : Raw rows) : Raw (complete rows) := cells (expandedMembers h)

theorem single_storage (s : String) : Single (Vive.Core.IR.WordWidth.storageName s) ↔ Single s := by
  by_cases eq : s = "word"
  · subst s; decide
  · simp [Vive.Core.IR.WordWidth.storageName,eq]

private theorem selected_field (key : Single k)
    (value : ∀ x, v = some x → Single x) (next : Single suffix) :
    Single (Vive.Surface.Frame.CodeColumns.typedField (k,v) suffix) := by
  have field : Single (if k.contains ':' then k else k ++ suffix) := by
    split <;> first | exact key | exact key.append next
  cases v with
  | none => exact field
  | some v => exact (field.append (by decide : Single "=")).append (value v rfl)

private theorem selected_group (src : Fields fields) :
    Written (Vive.Surface.Frame.CodeColumns.typedFields fields) := by
  unfold Vive.Surface.Frame.CodeColumns.typedFields Vive.Source.groupTypes
  refine (List.foldrRecOn (motive := fun (r : String × List String) => Single r.1 ∧ Written r.2)
    fields _ ⟨(by decide : Single ":"),empty⟩ ?_).2
  rintro ⟨suffix,xs⟩ ⟨next,tail⟩ ⟨k,v⟩ has
  obtain ⟨key,value⟩ := src _ has
  refine ⟨?_,prepend (selected_field key value next) tail⟩
  dsimp only
  split
  · rw [Text.dropWhile]
    intro mem
    apply key
    rw [←List.takeWhile_append_dropWhile (l:=k.toList) (p:=(· != ':'))]
    exact List.mem_append_right _ mem
  · exact next

theorem annotated (src : Raw rows) : Raw (Vive.Surface.Frame.CodeColumns.annotate rows) := by
  unfold Vive.Surface.Frame.CodeColumns.annotate
  split <;> try exact src
  rename_i fields found
  dsimp only
  split <;> try exact src
  intro r mem
  obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
  rw [Array.getElem?_toList,Array.getElem?_modify] at at_
  split at at_
  · obtain ⟨old,hit,rfl⟩ := Option.map_eq_some'.mp at_
    obtain ⟨row,read,words⟩ := Option.map_eq_some.mp found
    have data := src row (Array.mem_toList_iff.mpr (Array.mem_of_getElem? read))
    rw [words] at data
    exact prepend (by decide) (selected_group (cols (List.forall_mem_cons.mp data).2 (by simp [Fields])))
  · exact src r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))

end Projection

end Lines

end ViveProofs.Parser.Family
