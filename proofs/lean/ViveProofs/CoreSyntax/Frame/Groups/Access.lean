-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Entry
import ViveProofs.CoreSyntax.Argument

/-! A group expands into place slots. The ordered subsequence of
    read-only formals therefore survives every expansion unchanged. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Formal Field Signature)

theorem Entry.keeps (h : Entry fs ns p q) (before : Field.slot f ∈ p) : Field.slot f ∈ q := by
  obtain ⟨_,parts,rfl⟩ := h
  obtain ⟨ys,mem,read⟩ := parts.target before
  exact List.mem_flatten.mpr ⟨ys,mem,by rw [show ys = [Field.slot f] from read]; simp⟩

theorem Entry.formal (h : Entry fs ns (s : Signature).entry (t : Signature).entry) (mem : f ∈ s.formals) : f ∈ t.formals :=
  Layouts.Index.formal_iff.mpr (h.keeps (Layouts.Index.formal_iff.mp mem))

private def selectedReads (fields : List Field) := fields.filterMap fun
  | .slot f => if f.mode == .read then some f else none
  | _ => none

private theorem Item.reads (h : Item fs ns f slots) : selectedReads [f] = selectedReads slots := by
  cases f with
  | slot | capability => cases h; rfl
  | group w =>
    rcases h with ⟨u,_,rfl⟩ | ⟨_,_,rfl⟩
    · simp [selectedReads,fields,List.filterMap_map,Function.comp_def,formal]
    · rfl

private theorem Entry.reads (h : Entry fs ns xs ys) : selectedReads xs = selectedReads ys := by
  obtain ⟨_,parts,rfl⟩ := h
  have append (a b) : selectedReads (a ++ b) = selectedReads a ++ selectedReads b := List.filterMap_append
  induction parts with
  | nil => rfl
  | @cons x _ xs _ head _ ih =>
    change selectedReads ([x] ++ xs) = selectedReads (_ ++ _)
    rw [append,append,head.reads,ih]

private def indexed (s : Signature) :=
  s.formals.zipIdx.filter ((fun f : Formal => f.mode == .read) ∘ Prod.fst)

private theorem slots (s : Signature) : (indexed s).map Prod.fst = selectedReads s.entry := by
  unfold indexed
  rw [←List.filter_map,List.zipIdx_map_fst]
  unfold Signature.formals selectedReads
  rw [List.filter_filterMap]
  congr 1
  funext x
  cases x <;> rfl

private theorem positions (s : Signature) : (indexed s).map Prod.snd = s.requiredReadOnly := by
  unfold indexed Signature.requiredReadOnly
  rw [←List.filterMap_eq_map,List.filterMap_filter]
  rfl

private theorem read_at (s : Signature) {k : Nat} :
    (selectedReads s.entry)[k]? = some x ↔ ∃ i, s.requiredReadOnly[k]? = some i ∧ s.formals[i]? = some x := by
  rw [←slots,←positions,List.getElem?_map,List.getElem?_map]
  cases item : (indexed s)[k]? with
  | none => simp
  | some pair =>
    obtain ⟨f,i⟩ := pair
    have mem := (List.mem_filter.mp (List.mem_of_getElem? item)).1
    simp [List.mk_mem_zipIdx_iff_getElem?.mp mem]

theorem requirement {k i : Nat} (h : Entry fs ns (s : Signature).entry (t : Signature).entry)
    (at_ : s.requiredReadOnly[k]? = some i) (original : s.formals[i]? = some x) :
    ∃ j, t.requiredReadOnly[k]? = some j ∧ t.formals[j]? = some x := by
  rw [←read_at,←h.reads,read_at]
  exact ⟨i,at_,original⟩

end ViveProofs.CoreSyntax.Schemas.Groups
