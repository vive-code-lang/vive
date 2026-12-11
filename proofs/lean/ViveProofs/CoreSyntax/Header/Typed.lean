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

inductive TypedEntry : Option SlotMode → List String → List Formal → Prop
  | done : TypedEntry none [] []
  | value (next : TypedEntry (some .value) ws fs) : TypedEntry none ("val" :: ws) fs
  | share (plain : w ≠ "val") (name : SlotName w n vacant)
      (next : TypedEntry (some (mode.getD .place)) ws (f :: fs)) :
      TypedEntry mode (w :: ws) (earlier n vacant f :: f :: fs)
  | typed (colon : ':' ∈ w.toList) (slot : EntryItem w (mode.getD .place) (.slot f))
      (sep : Bool) (rest : TypedEntry none ws fs) :
      TypedEntry mode (w :: comma sep ++ ws) (f :: fs)

private theorem SlotName.noColon (h : SlotName w n v) : ':' ∉ w.toList := by
  have clean := h.1.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  rw [h.2]
  cases v <;> simp [vacancy] <;> exact clean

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
  | done | value => simp at eq
  | share _ name =>
    have no := name.1.excludes (c := ',') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
    have mem : ',' ∈ _ := (List.cons.inj eq).1.symm ▸ (show ',' ∈ ",".toList by decide)
    rw [name.2,List.mem_append] at mem
    rcases mem with mem | mem
    · exact no mem
    · unfold vacancy at mem; split at mem <;> simp at mem
  | typed colon =>
    rw [(List.cons.inj eq).1] at colon
    contradiction

theorem TypedEntry.read (h : TypedEntry mode ws fs) : Signature.typedFields mode ws = .ok fs := by
  induction h with
  | done => rfl
  | value _ ih => simpa [Signature.typedFields] using ih
  | share plain name _ ih =>
    have blank := (Text.contains_false _ _).mpr name.noColon
    rw [Signature.typedFields,if_neg (by simp [plain]),if_neg (by simp [blank]),
      storageSlotName_iff.mpr name]
    simp [ih,List.head!,earlier,bind,Except.bind,pure,Except.pure]
  | @typed w _ _ _ _ colon slot sep rest ih =>
    have marked := (Text.contains_iff _ _).mpr colon
    have plain : w ≠ "val" := fun same => by rw [same] at colon; contradiction
    rw [List.cons_append,Signature.typedFields,if_neg (by simp [plain]),if_pos marked,field_iff.mpr slot]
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
    by_cases val : w = "val"
    · subst w
      cases mode with
      | none => exact .value (typedFields_sound (by simpa using read))
      | some _ => simp [throw,throwThe,bind,Except.bind] at read
    rw [if_neg (by simp [val])] at read
    by_cases annotated : w.contains ':'
    · rw [if_pos annotated] at read
      simp only [pure_bind] at read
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
      simp only [pure_bind] at read
      obtain ⟨⟨n,v⟩,name,more⟩ := bind_iff.mp read
      obtain ⟨fs,tail,done⟩ := bind_iff.mp more
      cases done
      have rest := typedFields_sound tail
      cases fs with
      | nil => exact (rest.pending rfl).elim
      | cons f fs => exact .share val (storageSlotName_iff.mp name) rest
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
