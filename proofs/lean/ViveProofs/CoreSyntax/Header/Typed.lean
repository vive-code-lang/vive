-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Fields
import ViveProofs.Text.Cursor

/-! In a parenthesized entry a type closes a group. The names to its
    left share its type and mode but keep their own vacancy markers. -/
namespace ViveProofs.CoreSyntax.Header
open Vive.Source

def withoutComma (s : String) := if s.endsWith "," then s.dropRight 1 else s

def earlier (name : String) (vacant : Bool) (last : Formal) : Formal :=
  {last with name,live := last.type.isSome && !vacant}

inductive TypedEntry : Option Bool → List String → List Formal → Prop
  | done : TypedEntry none [] []
  | value (next : TypedEntry (some true) ws fs) : TypedEntry none ("val" :: ws) fs
  | share (plain : w ≠ "val") (name : SlotName w n vacant)
      (next : TypedEntry (some (mode.getD false)) ws (f :: fs)) :
      TypedEntry mode (w :: ws) (earlier n vacant f :: f :: fs)
  | typed (colon : ':' ∈ w.toList)
      (slot : EntryItem (withoutComma w) (mode.getD false) (.slot f))
      (rest : TypedEntry none ws fs) : TypedEntry mode (w :: ws) (f :: fs)

private theorem SlotName.noColon (h : SlotName w n v) : ':' ∉ w.toList := by
  have clean := h.1.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  rw [h.2]
  cases v <;> simp [vacancy] <;> exact clean

theorem withoutComma_append (w : String) :
    w = withoutComma w ++ (if w.endsWith "," then "," else "") := by
  apply String.ext
  cases h : w.endsWith ","
  · simp [withoutComma,h]
  · simpa [withoutComma,h] using (Text.endsWith_dropRight w ",").mp h

theorem typed_source (colon : ':' ∈ w.toList) (item : EntryItem (withoutComma w) role (.slot f)) :
    ∃ n ty vacant, Name n ∧ (withoutComma w).toList = n.toList ++ vacancy vacant ++ ':' :: ty.toList ∧
      typed n ty vacant role = .slot f := by
  generalize eq : Field.slot f = slot at item
  cases item with
  | capability _ | group _ => cases eq
  | bare known =>
    have no := known.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
    rw [withoutComma_append w] at colon
    cases flag : w.endsWith "," <;> simp [flag] at colon <;> exact (no colon).elim
  | typed src name _ _ => exact ⟨_,_,_,name,src,rfl⟩

theorem TypedEntry.pending (h : TypedEntry (some mode) ws fs) : fs ≠ [] := by
  cases h <;> simp

theorem TypedEntry.read (h : TypedEntry mode ws fs) : Signature.typedFields mode ws = .ok fs := by
  induction h with
  | done => rfl
  | value _ ih => simpa [Signature.typedFields] using ih
  | share plain name _ ih =>
    have blank := (Text.contains_false _ _).mpr name.noColon
    rw [Signature.typedFields,if_neg (by simp [plain]),if_neg (by simp [blank]),
      storageSlotName_iff.mpr name]
    simp [ih,List.head!,earlier,bind,Except.bind,pure,Except.pure]
  | @typed w _ _ _ _ colon slot _ ih =>
    have marked := (Text.contains_iff _ _).mpr colon
    have plain : w ≠ "val" := fun same => by rw [same] at colon; contradiction
    rw [Signature.typedFields,if_neg (by simp [plain]),if_pos marked]
    have seen := field_iff.mpr slot
    unfold withoutComma at seen
    simp [seen,ih,bind,Except.bind,pure,Except.pure]

theorem typedFields_iff : Signature.typedFields mode ws = .ok fs ↔ TypedEntry mode ws fs := by
  refine ⟨?_,TypedEntry.read⟩
  induction ws generalizing mode fs with
  | nil =>
    cases mode <;> simp [Signature.typedFields,throw,pure,Except.pure]
    rintro rfl
    exact .done
  | cons w ws ih =>
    rw [Signature.typedFields]
    by_cases val : w = "val"
    · subst w
      cases mode with
      | none => simpa using fun h => (TypedEntry.value (ih h))
      | some _ => simp [throw,throwThe,bind,Except.bind]
    rw [if_neg (by simp [val])]
    by_cases annotated : w.contains ':'
    · rw [if_pos annotated]
      simp only [pure_bind]
      intro h
      obtain ⟨field,read,more⟩ := bind_iff.mp h
      cases field with
      | group _ | capability _ => contradiction
      | slot f =>
        obtain ⟨_,tail,done⟩ := bind_iff.mp more
        cases done
        exact .typed ((Text.contains_iff _ _).mp annotated) (field_iff.mp read) (ih tail)
    · rw [if_neg annotated]
      simp only [pure_bind]
      intro h
      obtain ⟨⟨n,v⟩,name,more⟩ := bind_iff.mp h
      obtain ⟨fs,tail,done⟩ := bind_iff.mp more
      cases done
      have rest := ih tail
      cases fs with
      | nil => exact (rest.pending rfl).elim
      | cons f fs => exact .share val (storageSlotName_iff.mp name) rest

end ViveProofs.CoreSyntax.Header
