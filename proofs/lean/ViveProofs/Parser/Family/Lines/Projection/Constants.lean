-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.ColumnTypes
import ViveProofs.Parser.Family.Lines.Text
import ViveProofs.CodeColumns.Scope.Members
import ViveProofs.CodeColumns.Scope.Qualification
import ViveProofs.Text.Trim
import ViveProofs.Text.Pattern
import ViveProofs.Text.Suffix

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

private theorem literal (col : CellInput) (h : Single raw) : Single (col.literal raw) := by
  unfold CellInput.literal
  split
  · exact ((by decide : Single "\"").append h).append (by decide)
  · exact h

private theorem fallback (m : Single member) (h : Single raw) :
    Single (defaultValue member raw) := by
  unfold defaultValue
  split
  · exact left m _
  · exact h

private theorem merged {width : Nat} (m : Single member) (h : Fields ps) (valid : Written xs) :
    Written (interleave member width (ps.map CellInput.read) xs) := by
  induction ps generalizing width xs with
  | nil => exact valid
  | cons x ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have put {v ys} (word : Single v) (more : Written ys) :
        Written ((CellInput.read x).literal v :: interleave member (width - 1) (ps.map CellInput.read) ys) :=
      List.forall_mem_cons.mpr ⟨literal _ word,ih tail more⟩
    rw [List.map_cons]
    unfold interleave
    by_cases w : width > 0
    · rw [if_pos w]
      cases xs with
      | nil => simp [Written]
      | cons y ys =>
        obtain ⟨first,more⟩ := List.forall_mem_cons.mp valid
        exact put first more
    rw [if_neg w]
    cases e : x.2 with
    | some v =>
      have plan : (CellInput.read x).fallback = some (x.1.takeWhile (· != ':') ++ ":",v) := by simp [CellInput.read,e]
      rw [plan]
      dsimp only
      have fill := put (fallback m (head.2 _ e)) valid
      cases xs with
      | nil => exact fill
      | cons key xs =>
        cases xs with
        | nil => exact fill
        | cons value more =>
          dsimp only
          split
          · obtain ⟨_,rest⟩ := List.forall_mem_cons.mp valid
            obtain ⟨chosen,tail'⟩ := List.forall_mem_cons.mp rest
            exact put chosen tail'
          · exact fill
    | none =>
      have plan : (CellInput.read x).fallback = none := by simp [CellInput.read,e]
      rw [plan]
      cases xs with
      | nil => simp [Written]
      | cons y ys =>
        obtain ⟨first,more⟩ := List.forall_mem_cons.mp valid
        exact put first more

open Vive.Surface.Frame.CodeColumns (groupParts groupInput)

private def Front : Option String → Prop
  | none => True
  | some s => Single s

private theorem grouped (name : Single key) (src : Written xs) (valid : Front pending) :
    Written (groupParts key pending xs) := by
  induction xs generalizing pending with
  | nil =>
    cases pending with
    | none => simp [groupParts,Written]
    | some s =>
      change Single s at valid
      simpa [groupParts,Written] using valid
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.forall_mem_cons.mp src
    cases pending with
    | none =>
      rw [groupParts]
      split
      · exact ih hxs hx
      · exact List.forall_mem_cons.mpr ⟨hx,ih hxs True.intro⟩
    | some front =>
      change Single front at valid
      rw [groupParts]
      split
      · exact List.forall_mem_cons.mpr ⟨valid.append hx,ih hxs True.intro⟩
      · apply ih hxs
        apply (valid.append (by decide : Single " ")).append
        split
        · exact ((by decide : Single "\"").append name).append (by decide)
        · exact hx

private theorem group_input (parts : Bool) (key : Single member) (src : Written xs) :
    Written (groupInput parts member xs) := by
  unfold groupInput
  split
  · exact grouped (left key _) src True.intro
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
        have parts := group_input (((constants fields).map CellInput.read).any (·.bytes)) one more
        dsimp only
        refine List.forall_mem_cons.mpr ⟨one,?_⟩
        exact merged one names (split_cells parts)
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

private theorem role_spelling {s : String} (ok : Vive.Identifier.valid (Vive.Surface.Frame.CodeColumns.familyRole s).1) :
    Single s := by
  by_cases tagged : s.endsWith ".mask" = true
  · simp only [Vive.Surface.Frame.CodeColumns.familyRole,tagged,↓reduceIte] at ok
    rw [Grammar.Lexical.name_iff] at ok
    have tail := (Text.endsWith_dropRight s ".mask").mp tagged
    rw [show ".mask".length = 5 by decide] at tail
    generalize s.dropRight 5 = key at tail ok
    change '\n' ∉ s.toList
    rw [tail]
    exact List.not_mem_append (name ok) (by decide)
  · simp only [Vive.Surface.Frame.CodeColumns.familyRole,tagged,↓reduceIte] at ok
    rw [Grammar.Lexical.name_iff] at ok
    exact name ok

theorem single_storage (s : String) : Single (Vive.Core.IR.WordWidth.storageName s) ↔ Single s := by
  by_cases eq : s = "word"
  · subst s; decide
  · simp [Vive.Core.IR.WordWidth.storageName,eq]

private theorem width_spelling (h : Vive.Core.IR.WordWidth.storageName s = CodeColumns.typeName e) :
    Single s := (single_storage _).mp (h.symm ▸ encoding e)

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
      have family := role_spelling valid.2
      have end_ : Single tail := by
        change '\n' ∉ tail.toList
        rw [suffix]
        exact List.not_mem_append family (by decide)
      rw [Text.Pattern.two split_]
      exact ((width_spelling h).append (by decide : Single "<")).append end_
    · dsimp only at h; exact h.symm ▸ encoding e
  · exact width_spelling h

private theorem selected_field (types : ColumnTypes) (key : Single k)
    (value : ∀ x, v = some x → Single x) (next : Single suffix) :
    Single (types.field (k,v) suffix) := by
  let typed := if k.contains ':' then k else (types[k]?.map Subtype.val).getD (k ++ suffix)
  have field : Single typed := by
    unfold typed
    split
    · exact key
    cases types[k]? with
    | none => exact key.append next
    | some t =>
      obtain ⟨site,col,read⟩ := t.property
      obtain ⟨key,ty,split_,enc,label,_⟩ := (CodeColumns.field_iff ..).mp read
      change Single t.val
      rw [Text.Pattern.two split_]
      exact ((name label).append (by decide : Single ":")).append (type_spelling enc)
  cases v with
  | none => exact field
  | some v => exact (field.append (by decide : Single "=")).append (value v rfl)

private theorem selected_group (types : ColumnTypes) (src : Fields fields) :
    Written (types.group fields) := by
  unfold ColumnTypes.group Vive.Source.groupTypes
  dsimp only
  generalize hstep : (fun (entry : String × Option String) (suffix,rest) =>
    let next := if entry.1.contains ':' then entry.1.dropWhile (· != ':') else suffix
    (next,types.field entry suffix :: rest)) = step
  suffices h : Single (fields.foldr step (":",[])).1 ∧ Written (fields.foldr step (":",[])).2 from h.2
  induction fields with
  | nil => exact ⟨(by decide : Single ":"),by simp [Written]⟩
  | cons field fields ih =>
    obtain ⟨k,v⟩ := field
    obtain ⟨⟨key,value⟩,more⟩ := List.forall_mem_cons.mp src
    obtain ⟨next,tail⟩ := ih more
    rw [List.foldr_cons]
    generalize fields.foldr step (":",[]) = rest at next tail ⊢
    cases rest with
    | mk suffix xs =>
      rw [←hstep]
      refine ⟨?_,List.forall_mem_cons.mpr ⟨selected_field types key value next,tail⟩⟩
      dsimp only
      split
      · rw [Text.dropWhile]
        intro mem
        apply key
        rw [←List.takeWhile_append_dropWhile (l:=k.toList) (p:=(· != ':'))]
        exact List.mem_append_right _ mem
      · exact next

private theorem selected_words (types : ColumnTypes) (src : Written xs) : Written (types.words xs) := by
  unfold ColumnTypes.words
  split <;> try exact src
  split <;> try exact src
  exact List.forall_mem_cons.mpr ⟨by decide,selected_group types (cols (List.forall_mem_cons.mp src).2)⟩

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
