-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Catalog
import ViveProofs.Parser.Family.Lines.Projection.Constants
import ViveProofs.Parser.Family.Lookup.Document
import ViveProofs.Text.Pattern

/-! The source attributes available to a tuple loop contain
    whole cells. Qualification can prefix a member with its
    named family while preserving the lexical line boundary. -/
namespace ViveProofs.Parser.Family
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Source (Declaration)
open Vive.Surface.Frame.CodeColumns (qualify)
open ViveProofs.CodeColumns (Schema)
open ViveProofs.CodeColumns.Scope (Each Assign Row cells Matrix filled position)

def Items (d : Declaration) := ∀ x ∈ d.body.toList.drop 1, Written x.words

private theorem handed {R : α → β → Prop} {P : α → Prop} {Q : β → Prop} (h : Each R xs ys) (all_ : ∀ x ∈ xs, P x) (lift : ∀ a b, R a b → P a → Q b) :
    ∀ y ∈ ys, Q y := by
  induction h with
  | nil => simp
  | cons hit _ ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp all_
    exact List.forall_mem_cons.mpr ⟨lift _ _ hit one,ih rest⟩

private theorem family (h : Each Assign labels fields) (hit : position fields j = some f) : Single f.1 := by
  have clean : ∀ b ∈ fields, ∀ f, b.2 = some f → Single f.1 :=
    handed h (P:=fun _ => True) (by simp) (fun _ _ at_ _ _ ok => name (at_.name ok))
  cases got : fields[j]? with
  | none => simp [position,got] at hit
  | some b => exact clean b (List.mem_of_getElem? got) f (by simpa [position,got] using hit)

private theorem qualified_row (h : Each Assign labels fields) (ok : CodeColumns.Scope.Row fields from_ to_) (input : Written from_.words) :
    Written to_.words := by
  obtain ⟨label,xs,ys,src,values,rfl⟩ := ok
  rw [src] at input
  obtain ⟨head,tail⟩ := List.forall_mem_cons.mp input
  change Written (label::ys)
  refine List.forall_mem_cons.mpr ⟨head,?_⟩
  have size : ys.length = xs.length := by simpa using values.length
  intro v mem
  obtain ⟨i,live,rfl⟩ := List.mem_iff_getElem.mp mem
  have in_ : i < xs.length := by omega
  obtain ⟨w,slot,tag⟩ := cells.get values (List.getElem?_eq_getElem in_)
  have eq : ys[i] = w := (List.getElem?_eq_some_iff.mp slot).2
  rw [eq]
  have clean := tail _ (List.getElem_mem in_)
  cases kind : position fields i <;> rw [kind] at tag
  · rwa [tag]
  · rename_i role
    rcases role with ⟨label,mask⟩
    have base : Single label := family h kind
    have key := (base.append (by decide : Single "::")).append clean
    simp only [CodeColumns.Scope.Select] at tag
    split at tag
    · rw [tag]; exact base.append (by decide : Single "::[]")
    · rw [tag.2]; split
      · exact key.append (by decide : Single ".mask")
      · exact key

private theorem pieces (s : Single raw) (h : raw.splitOn sep = [a,b]) : Single a ∧ Single b := by
  rw [Text.Pattern.two h] at s
  change '\n' ∉ (a.toList ++ sep.toList) ++ b.toList at s
  simp only [List.mem_append,not_or] at s
  exact ⟨s.1.1,s.2⟩

private theorem assigned (h : Assign raw col) (s : Single raw) : Single col.1 := by
  obtain ⟨n,ty,split_,rfl⟩ := h
  obtain ⟨label,kind⟩ := pieces s split_
  apply (label.append (by decide : Single ":")).append
  unfold Vive.Surface.Frame.CodeColumns.storage
  split
  · rename_i eq
    dsimp only
    split
    · exact (single_storage _).mpr (pieces kind eq).1
    · exact kind
  · exact (single_storage _).mpr kind

private theorem schema_row (head : Raw d.body) (ok : Schema d fields) (names : Each Assign fields labels) :
    Written ("columns" :: labels.map Prod.fst) := by
  obtain ⟨_,r,idx,words,_⟩ := ok
  have cols := head _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? idx))
  rw [words] at cols
  have labels_ : ∀ f ∈ labels, Single f.1 :=
    handed names (List.forall_mem_cons.mp cols).2 (fun _ _ => assigned)
  simpa [Written] using And.intro (by decide : Single "columns") labels_

theorem qualify_rows (in_ : Raw d.body) (read : qualify d locate = .ok out) : Raw out.body := by
  have head := fill in_
  by_cases present : ∃ fields, Schema (filled d) fields ∧ fields.any (·.contains '<')
  · obtain ⟨fields,ok,yes⟩ := present
    obtain ⟨labels,rows,names,data,rfl⟩ := (ViveProofs.CodeColumns.Scope.qualify_iff ok yes).mp read
    have tail : Items (filled d) := fun _ m => head _ (List.mem_of_mem_drop m)
    unfold Raw
    rw [List.toList_toArray]
    exact List.forall_mem_cons.mpr ⟨schema_row head ok names,handed data tail (fun _ _ => qualified_row names)⟩
  have plain {fields} (ok : Schema (filled d) fields) : fields.any (·.contains '<') = false :=
    Bool.eq_false_iff.mpr (fun yes => present ⟨fields,ok,yes⟩)
  by_cases full : ∃ fields, Schema (filled d) fields ∧ fields.any (·.endsWith ":word")
  · obtain ⟨fields,ok,yes⟩ := full
    obtain ⟨labels,names,rfl⟩ := (ViveProofs.CodeColumns.Scope.alias_iff ok (plain ok) yes).mp read
    intro row mem
    simp only [Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact head _ old
    · exact schema_row head ok names
  have eq := ViveProofs.CodeColumns.Scope.unchanged (d:=d) (locate:=locate)
    (fun f h => ⟨plain h,Bool.eq_false_iff.mpr (fun yes => full ⟨f,h,yes⟩)⟩)
  rw [eq] at read
  cases read; exact head

theorem qualify_items (in_ : Raw d.body) (read : qualify d locate = .ok out) : Items out :=
  fun _ m => qualify_rows in_ read _ (List.mem_of_mem_drop m)

private theorem block_rows {lines : Array String} (input : Written lines.toList) :
    Raw (Lookup.rows path (lines.toList.drop (pos+1)) (pos+2) layout).toArray := by
  intro r mem
  obtain ⟨⟨s,n⟩,in_,read⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,index⟩ := List.mem_iff_getElem?.mp in_
  rw [List.getElem?_zipIdx] at index
  obtain ⟨_,idx,match_⟩ := Option.map_eq_some.mp index
  cases match_
  have kept := List.mem_of_getElem? idx
  have text : Single s := by
    apply input
    apply List.mem_of_mem_drop (i:=pos+1)
    rw [←List.takeWhile_append_dropWhile (l:=lines.toList.drop (pos+1)) (p:=fun x => !Codes.Lookup.boundary layout x)]
    exact List.mem_append_left _ kept
  change (do guard (!(Vive.Source.tokens s).isEmpty); pure (⟨pos+2+j,.text (Vive.Source.tokens s),some path,1⟩ : Line)) = some r at read
  cases ts : (Vive.Source.tokens s).isEmpty <;> simp [guard,ts] at read
  · cases read; exact words text
  · contradiction

theorem catalog_raw {header : Line} {schema : List String} {body : Array Line} (fields : Written schema) (input : Raw body) :
    Raw (Vive.Source.Headers.catalogRows header schema body) := by
  unfold Vive.Source.Headers.catalogRows
  split
  · intro row mem
    simp only [Array.toList_flatMap,List.mem_flatMap,Array.toList_map,List.mem_map,List.toList_toArray] at mem
    obtain ⟨parent,fromRow,key,hit,rfl⟩ := mem
    exact List.forall_mem_singleton.mpr (input _ fromRow _ hit)
  · intro row mem
    simp only [Array.toList_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with rfl | hit
    · exact fields
    · exact input _ hit

private theorem assigned_words (xs : List String) (h : Written xs) :
    Written (xs.foldr Vive.Source.Headers.assignmentWord []) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have rest := ih tail
    rw [List.foldr_cons]
    cases right : xs.foldr Vive.Source.Headers.assignmentWord [] with
    | nil => exact List.forall_mem_singleton.mpr head
    | cons y ys =>
      rw [right] at rest
      simp only [Vive.Source.Headers.assignmentWord]
      split
      · obtain ⟨first,more⟩ := List.forall_mem_cons.mp rest
        exact List.forall_mem_cons.mpr ⟨head.append first,more⟩
      · exact List.forall_mem_cons.mpr ⟨head,rest⟩

private theorem assigned_row (r : Line) (h : Written r.words) :
    Written (Vive.Source.Headers.memberRow r).words := by
  unfold Vive.Source.Headers.memberRow
  split
  · exact assigned_words r.words h
  · exact h

theorem declaration_raw {header : Line} {get : Bool → Array Line} (form : FormWritten style)
    (body : ∀ layout, Raw (get layout)) :
    Raw (Vive.Source.Headers.catalogDeclaration style header get).body := by
  have mapped b : Raw ((get b).map Vive.Source.Headers.memberRow) := by
    simp only [Raw,Array.toList_map,List.forall_mem_map]
    exact fun r m => assigned_row r (body b r m)
  cases style with
  | block => exact mapped false
  | row opts first rest =>
    have h := assigned_row {header with content := .text (first :: rest)} form
    simpa [Vive.Source.Headers.catalogDeclaration, Raw] using h
  | layout opts schema => exact catalog_raw form (mapped true)

theorem capture (input : Written lines.toList) (header : Written ws) :
    Raw (Vive.Surface.Frame.CodeLookup.capture path lines pos ws types).body := by
  apply fill
  apply captured
  apply declaration_raw (form_written header)
  intro layout r mem
  rw [Lookup.members_eq] at mem
  exact block_rows input _ mem

end Projection

end Lines

end ViveProofs.Parser.Family
