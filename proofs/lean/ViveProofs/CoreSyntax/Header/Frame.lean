-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Fields

/-! C-LEX-001. The entry and both ordinary exits of a physical
    procedure are read in declaration order. The proof covers the header
    tokens before resolution of type names, frame groups and grants. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

/-- The val marker belongs to the next field. It cannot be the last
    token or repeat. Slot names such as val:word remain whole tokens. -/
inductive Entry : List String → List Field → Prop
  | nil : Entry [] []
  | ordinary (plain : token ≠ "val") (head : EntryItem token false item)
      (tail : Entry tokens items) : Entry (token :: tokens) (item :: items)
  | value (plain : token ≠ "val") (head : EntryItem token true item)
      (tail : Entry tokens items) : Entry ("val" :: token :: tokens) (item :: items)

private theorem ordinary_step (plain : token ≠ "val") :
    Signature.fields (token :: rest) = (do
      return (← Signature.field token false) :: (← Signature.fields rest)) :=
  Signature.fields.eq_5 _ _ (by simp [plain]) (by simp [plain]) (by simp [plain])

theorem Entry.read (h : Entry tokens items) : Signature.fields tokens = .ok items := by
  induction h with
  | nil => rfl
  | ordinary plain head _ ih =>
    rw [ordinary_step plain, field_iff.mpr head]
    simp [ih, bind, Except.bind, pure, Except.pure]
  | value plain head _ ih =>
    rw [Signature.fields.eq_4 _ _ plain, field_iff.mpr head]
    simp [ih, bind, Except.bind, pure, Except.pure]

theorem fields_iff : Signature.fields tokens = .ok items ↔ Entry tokens items := by
  constructor
  · intro read
    induction tokens using Signature.fields.induct generalizing items with
    | case1 => cases read; exact .nil
    | case2 | case3 => contradiction
    | case4 token rest plain ih =>
      rw [Signature.fields.eq_4 _ _ plain] at read
      simp only [bind_iff, pure, Except.pure, Except.ok.injEq] at read
      obtain ⟨_,head,_,tail,rfl⟩ := read
      exact .value plain (field_iff.mp head) (ih tail)
    | case5 token rest empty pair other ih =>
      have plain : token ≠ "val" := by
        intro hit
        cases rest with
        | nil => exact empty hit rfl
        | cons x xs => exact other x xs hit rfl
      rw [ordinary_step plain] at read
      simp only [bind_iff, pure, Except.pure, Except.ok.injEq] at read
      obtain ⟨_,head,_,tail,rfl⟩ := read
      exact .ordinary plain (field_iff.mp head) (ih tail)
  · exact Entry.read

/-- The grammar fixes the whole sequence, including order and mode.
    A clause must have content even when it denotes an empty list. -/
inductive Frame : List String → Signature → Prop
  | frame (noOk : "ok" ∉ raw) (noErr : "err" ∉ yes)
      (names : Contents raw tokens) (places : Entry tokens items)
      (success : ExitClause yes ok) (failure : ExitClause no err) :
      Frame ("in" :: (raw ++ "ok" :: (yes ++ "err" :: no))) {entry := items, ok, err}

theorem Frame.read (h : Frame words f) : Signature.parse words = .ok f := by
  cases h with
  | @frame raw yes tokens items ok no err noOk noErr names places success failure =>
    have a := splitClause_iff.mpr (show Split "ok" (raw ++ "ok" :: (yes ++ "err" :: no)) raw _ from ⟨rfl, noOk⟩)
    have b := splitClause_iff.mpr (show Split "err" (yes ++ "err" :: no) yes no from ⟨rfl, noErr⟩)
    rw [Signature.parse.eq_1, a]
    simp [b, items_iff.mpr names, places.read, exit_iff.mpr success, exit_iff.mpr failure,
      bind, Except.bind, pure, Except.pure]

theorem signature_iff : Signature.parse words = .ok f ↔ Frame words f := by
  constructor
  · intro read
    unfold Signature.parse at read
    split at read
    · simp only [bind_iff, pure, Except.pure, Except.ok.injEq] at read
      obtain ⟨⟨raw,tail⟩,arg,⟨yes,no⟩,exits,_,entry,_,items,_,ok,_,err,rfl⟩ := read
      obtain ⟨rfl,first⟩ := splitClause_iff.mp arg
      obtain ⟨rfl,next⟩ := splitClause_iff.mp exits
      exact .frame first next (items_iff.mp entry) (fields_iff.mp items) (exit_iff.mp ok) (exit_iff.mp err)
    · contradiction
  · exact Frame.read

theorem EntryItem.slot (h : EntryItem token value (.slot f)) : Name f.name ∧ f.byValue = value := by
  rcases h with marked | ⟨_,h⟩
  · unfold marker at marked
    split at marked
    · cases marked
    · split at marked
      · cases marked
      · split at marked <;> cases marked
  · generalize e : Field.slot f = item at h
    generalize parts : token.splitOn ":" = tokens at h
    cases h with
    | bare name => cases e; exact ⟨name, rfl⟩
    | typed name _ =>
      unfold typed at e
      split at e <;> cases e <;> exact ⟨name.1, rfl⟩

theorem EntryItem.value (h : EntryItem token true item) :
    ∃ f, item = .slot f ∧ f.byValue = true := by
  rcases h with marked | ⟨_,place⟩
  · contradiction
  · generalize parts : token.splitOn ":" = tokens at place
    cases place with
    | bare _ => exact ⟨_, rfl, rfl⟩
    | typed _ _ =>
      unfold typed
      split <;> exact ⟨_, rfl, rfl⟩

theorem Entry.names (h : Entry tokens items) (member : Field.slot f ∈ items) : Name f.name := by
  induction h with
  | nil => cases member
  | ordinary _ head _ ih | value _ head _ ih =>
    rcases List.mem_cons.mp member with rfl | after
    · exact head.slot.1
    · exact ih after

theorem Frame.names (h : Frame words sig) (member : f ∈ sig.formals) : Name f.name := by
  obtain ⟨field,here,result⟩ := List.mem_filterMap.mp member
  cases field <;> cases result
  cases h with | frame _ _ _ entry => exact entry.names here

end ViveProofs.CoreSyntax.Header
