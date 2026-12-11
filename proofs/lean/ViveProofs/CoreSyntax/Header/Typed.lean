-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Fields
import ViveProofs.CoreSyntax.Header.Commas

/-! In a parenthesized entry a type closes a group. The names to its
    left share its type and mode but keep their own vacancy markers. -/
namespace ViveProofs.CoreSyntax.Header
open Vive.Source

def earlier (name : String) (vacant : Bool) (last : Formal) : Formal :=
  {last with name,live := last.type.isSome && !vacant}

def comma (present : Bool) := if present then [","] else []

inductive Marker : String → SlotMode → Prop
  | val : Marker "val" .value
  | read : Marker "read" .read
  | edit : Marker "edit" .edit

theorem marker_iff : SlotMode.marker? w = some m ↔ Marker w m := by
  constructor
  · unfold SlotMode.marker?
    split
    · rename_i key; cases beq_iff_eq.mp key; rintro ⟨⟩; exact .val
    split
    · rename_i key; cases beq_iff_eq.mp key; rintro ⟨⟩; exact .read
    split
    · rename_i key; cases beq_iff_eq.mp key; rintro ⟨⟩; exact .edit
    · simp
  · intro h; cases h <;> rfl

theorem plain_iff : SlotMode.marker? w = none ↔ w ≠ "val" ∧ w ≠ "read" ∧ w ≠ "edit" := by
  by_cases v : w = "val" <;> by_cases r : w = "read" <;> by_cases e : w = "edit" <;> simp [SlotMode.marker?,v,r,e]

inductive TypedEntry : Option SlotMode → List String → List Formal → Prop
  | done : TypedEntry none [] []
  | marked (key : Marker w m) (next : TypedEntry (some m) ws fs) : TypedEntry none (w :: ws) fs
  | share (plain : w ≠ "val" ∧ w ≠ "read" ∧ w ≠ "edit") (name : SlotName w n vacant)
      (next : TypedEntry (some (mode.getD .place)) ws (f :: fs)) :
      TypedEntry mode (w :: ws) (earlier n vacant f :: f :: fs)
  | typed (colon : ':' ∈ w.toList) (slot : EntryItem w (mode.getD .place) (.slot f))
      (sep : Bool) (rest : TypedEntry none ws fs) :
      TypedEntry mode (w :: comma sep ++ ws) (f :: fs)

private theorem SlotName.excludes (h : SlotName w n v)
    (bad : ¬ Grammar.Lexical.Subsequent c true) (suffix : c ≠ '?') : c ∉ w.toList := by
  rw [h.2,List.mem_append,not_or]
  exact ⟨h.1.excludes bad,by cases v <;> simp [vacancy,suffix]⟩

theorem typed_source (colon : ':' ∈ w.toList) (item : EntryItem w role (.slot f)) :
    ∃ n ty vacant, Name n ∧ w.toList = n.toList ++ vacancy vacant ++ ':' :: ty.toList ∧
      typed n ty vacant role = .slot f := by
  generalize eq : Field.slot f = slot at item
  cases item with
  | capability _ | group _ => cases eq
  | bare known =>
    have no := known.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
    exact (no colon).elim
  | typed src name _ _ => exact ⟨_,_,_,name,src,rfl⟩

theorem TypedEntry.pending (h : TypedEntry (some mode) ws fs) : fs ≠ [] := by
  cases h <;> simp

private theorem TypedEntry.notComma (h : TypedEntry mode ws fs) : ∀ tail, ws ≠ "," :: tail := by
  intro tail eq
  cases h with
  | done => simp at eq
  | marked key => cases key <;> simp at eq
  | share _ name =>
    have no := name.excludes (c := ',') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
    rw [(List.cons.inj eq).1] at no
    contradiction
  | typed colon =>
    rw [(List.cons.inj eq).1] at colon
    contradiction

theorem TypedEntry.read (h : TypedEntry mode ws fs) : Signature.typedFields mode ws = .ok fs := by
  induction h with
  | done => rfl
  | marked key _ ih => simpa [Signature.typedFields,marker_iff.mpr key] using ih
  | share plain name _ ih =>
    have no := name.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
    have blank := (Text.contains_false _ _).mpr no
    rw [Signature.typedFields,plain_iff.mpr plain]
    simp only [pure_bind,blank,Bool.false_eq_true,if_false,storageSlotName_iff.mpr name]
    simp [ih,List.head!,earlier,bind,Except.bind,pure,Except.pure]
  | @typed w _ _ _ _ colon slot sep rest ih =>
    have marked := (Text.contains_iff _ _).mpr colon
    have plain : w ≠ "val" ∧ w ≠ "read" ∧ w ≠ "edit" := by
      refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> contradiction
    rw [List.cons_append,Signature.typedFields,plain_iff.mpr plain]
    simp only [pure_bind,if_pos marked,field_iff.mpr slot]
    cases sep <;> simp [comma,ih,bind,Except.bind,pure,Except.pure]
    split
    · exact (rest.notComma _ rfl).elim
    · simp [ih]

private theorem typedFields_sound (read : Signature.typedFields mode ws = .ok fs) : TypedEntry mode ws fs := by
  cases ws with
  | nil =>
    cases mode <;> simp [Signature.typedFields,throw,pure,Except.pure] at read
    subst fs
    exact .done
  | cons w ws =>
    rw [Signature.typedFields] at read
    cases mark : SlotMode.marker? w
    case some m =>
      rw [mark] at read
      cases mode with
      | none => exact .marked (marker_iff.mp mark) (typedFields_sound (by simpa using read))
      | some _ => simp [throw,throwThe,bind,Except.bind] at read
    rw [mark] at read
    simp only [pure_bind] at read
    by_cases annotated : w.contains ':'
    · rw [if_pos annotated] at read
      obtain ⟨field,seen,more⟩ := bind_iff.mp read
      cases field with
      | group _ | capability _ => contradiction
      | slot f =>
        have colon := (Text.contains_iff _ _).mp annotated
        have slot := field_iff.mp seen
        dsimp only at more
        split at more <;> obtain ⟨_,tail,done⟩ := bind_iff.mp more <;> cases done
        · exact .typed colon slot true (typedFields_sound tail)
        · exact .typed colon slot false (typedFields_sound tail)
    · rw [if_neg annotated] at read
      obtain ⟨⟨n,v⟩,name,more⟩ := bind_iff.mp read
      obtain ⟨fs,tail,done⟩ := bind_iff.mp more
      cases done
      have rest := typedFields_sound tail
      cases fs with
      | nil => exact (rest.pending rfl).elim
      | cons f fs => exact .share (plain_iff.mp mark) (storageSlotName_iff.mp name) rest
termination_by ws.length

theorem typedFields_iff : Signature.typedFields mode ws = .ok fs ↔ TypedEntry mode ws fs :=
  ⟨typedFields_sound,TypedEntry.read⟩

def GroupedEntry (ws : List String) (fs : List Formal) :=
  ∃ xs, Layouts.Segments Commas.Split ws xs ∧ TypedEntry none xs fs

theorem GroupedEntry.slots (h : GroupedEntry ws fs) : TypedEntry none (ws.flatMap Signature.groupWords) fs := by
  obtain ⟨_,split,slots⟩ := h
  rw [Commas.words_iff.mp split]
  exact slots

theorem grouped_iff : Signature.grouped ws = .ok fs ↔ GroupedEntry ws fs :=
  ⟨fun h => ⟨_,Commas.words_iff.mpr rfl,typedFields_iff.mp h⟩,fun h => h.slots.read⟩

end ViveProofs.CoreSyntax.Header
