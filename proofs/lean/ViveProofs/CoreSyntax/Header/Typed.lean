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

abbrev Annotated (w : String) := ':' ∈ w.toList ∨ w.toList.head? = some '@' ∨ w.toList.head? = some '%'

private theorem starts (w : String) (c : Char) : hasMarker w c ↔ w.toList.head? = some c := by
  rw [hasMarker,Text.startsWith_iff]
  cases w.toList <;> simp

private theorem annotation_iff :
    (w.contains ':' || hasMarker w '@' || hasMarker w '%') ↔ Annotated w := by
  simp only [Annotated,Bool.or_eq_true,Text.contains_iff,starts,or_assoc]

inductive TypedEntry : Option SlotMode → List String → List Field → Prop
  | done : TypedEntry none [] []
  | marked (key : Marker w m) (next : TypedEntry (some m) ws fs) : TypedEntry none (w :: ws) fs
  | share (plain : w ≠ "val" ∧ w ≠ "read" ∧ w ≠ "edit") (name : SlotName w n vacant)
      (next : TypedEntry (some (mode.getD .place)) ws (.slot f :: fs)) :
      TypedEntry mode (w :: ws) (.slot (earlier n vacant f) :: .slot f :: fs)
  | typed (closed : Annotated w) (slot : EntryItem w (mode.getD .place) f)
      (sep : Bool) (rest : TypedEntry none ws fs) :
      TypedEntry mode (w :: comma sep ++ ws) (f :: fs)

private theorem SlotName.excludes (h : SlotName w n v)
    (bad : ¬ Grammar.Lexical.Subsequent c true) (suffix : c ≠ '?') : c ∉ w.toList := by
  rw [h.2,List.mem_append,not_or]
  exact ⟨h.1.excludes bad,by cases v <;> simp [vacancy,suffix]⟩

theorem typed_source (closed : Annotated w) (item : EntryItem w role (.slot f)) :
    ∃ n ty vacant, Name n ∧ w.toList = n.toList ++ vacancy vacant ++ ':' :: ty.toList ∧
      typed n ty vacant role = .slot f := by
  generalize eq : Field.slot f = slot at item
  cases item with
  | capability _ | group _ => cases eq
  | bare known =>
    have no := known.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
    obtain ⟨cap,grp⟩ := known.unmarked (token := w) (after := []) (by simp)
    have hit := annotation_iff.mpr closed
    simp only [(Text.contains_false _ _).mpr no,cap,grp,Bool.or_false,Bool.false_eq_true] at hit
  | typed src name _ _ => exact ⟨_,_,_,name,src,rfl⟩

private theorem TypedEntry.notComma (h : TypedEntry mode ws fs) : ∀ tail, ws ≠ "," :: tail := by
  intro tail eq
  cases h with
  | done => simp at eq
  | marked key => cases key <;> simp at eq
  | share _ name =>
    have no := name.excludes (c := ',') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
    rw [(List.cons.inj eq).1] at no
    contradiction
  | typed closed =>
    rw [(List.cons.inj eq).1] at closed
    exact (by decide : ¬ Annotated ",") closed

theorem TypedEntry.read (h : TypedEntry mode ws fs) : Signature.typedFields mode ws = .ok fs := by
  induction h with
  | done => rfl
  | marked key _ ih => simpa [Signature.typedFields,marker_iff.mpr key] using ih
  | share plain name _ ih =>
    have no := name.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
    obtain ⟨cap,grp⟩ := name.1.unmarked name.2
    have blank := (Text.contains_false _ _).mpr no
    rw [Signature.typedFields,plain_iff.mpr plain]
    simp only [pure_bind,blank,cap,grp,Bool.or_false,Bool.false_eq_true,if_false,storageSlotName_iff.mpr name]
    simp [ih,earlier,bind,Except.bind,pure,Except.pure]
  | @typed w _ _ _ _ closed slot sep rest ih =>
    have marked := annotation_iff.mpr closed
    have plain : w ≠ "val" ∧ w ≠ "read" ∧ w ≠ "edit" := by
      refine ⟨?_,?_,?_⟩ <;> rintro rfl
      · exact (by decide : ¬Annotated "val") closed
      · exact (by decide : ¬Annotated "read") closed
      · exact (by decide : ¬Annotated "edit") closed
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
    by_cases annotated : w.contains ':' || hasMarker w '@' || hasMarker w '%'
    · rw [if_pos annotated] at read
      obtain ⟨_,seen,more⟩ := bind_iff.mp read
      have closed := annotation_iff.mp annotated
      have slot := field_iff.mp seen
      split at more <;> obtain ⟨_,tail,done⟩ := bind_iff.mp more <;> cases done
      · exact .typed closed slot true (typedFields_sound tail)
      · exact .typed closed slot false (typedFields_sound tail)
    · rw [if_neg annotated] at read
      obtain ⟨⟨n,v⟩,name,more⟩ := bind_iff.mp read
      obtain ⟨fs,tail,done⟩ := bind_iff.mp more
      split at done
      · cases done
        exact .share (plain_iff.mp mark) (storageSlotName_iff.mp name) (typedFields_sound tail)
      · contradiction
termination_by ws.length

theorem typedFields_iff : Signature.typedFields mode ws = .ok fs ↔ TypedEntry mode ws fs :=
  ⟨typedFields_sound,TypedEntry.read⟩

def GroupedEntry (ws : List String) (fs : List Field) :=
  ∃ xs, Layouts.Segments Commas.Split ws xs ∧ TypedEntry none xs fs

theorem GroupedEntry.slots (h : GroupedEntry ws fs) : TypedEntry none (ws.flatMap Signature.groupWords) fs := by
  obtain ⟨_,split,slots⟩ := h
  rw [Commas.words_iff.mp split]
  exact slots

theorem grouped_iff : Signature.grouped ws = .ok fs ↔ GroupedEntry ws fs :=
  ⟨fun h => ⟨_,Commas.words_iff.mpr rfl,typedFields_iff.mp h⟩,fun h => h.slots.read⟩

end ViveProofs.CoreSyntax.Header
