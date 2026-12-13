-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Clauses
import ViveProofs.Grammar.Identifier
import ViveProofs.Text.Qualified

/-! Source identifiers and the optional vacancy suffix on an entry slot. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.SourceSlots (storageSlotName identifier)
open Grammar.Lexical (Initial Subsequent)
open ViveProofs.Text

abbrev Name (n : String) := Grammar.Lexical.Name n true

theorem identifier_iff : identifier text = .ok name ↔ Name text ∧ name = text := by
  unfold identifier
  by_cases h : Vive.Identifier.valid text true
  · simp [h, Grammar.Lexical.name_iff _ _ |>.mp h, Name, eq_comm]
  · have no : ¬Name text := fun h' => h ((Grammar.Lexical.name_iff _ _).mpr h')
    simp [h, no]
    split <;> simp

theorem Name.excludes (h : Name name) (reserved : ¬ Subsequent c true) : c ∉ name.toList := by
  unfold Name Grammar.Lexical.Name at h
  cases es : name.toList with
  | nil => simp
  | cons a cs =>
    rw [es] at h
    intro mem
    rcases List.mem_cons.mp mem with rfl | after
    · exact reserved (.inl h.1)
    · exact reserved (h.2 _ after)

theorem Name.first (h : Name name) : ∃ c cs, name.toList = c :: cs ∧ Initial c := by
  unfold Name Grammar.Lexical.Name at h
  cases es : name.toList with
  | nil => rw [es] at h; contradiction
  | cons c cs => rw [es] at h; exact ⟨c,cs,rfl,h.1⟩

def ColumnKey (n owner field : String) :=
  n = owner ++ "." ++ field ∧ Name owner ∧ Grammar.Lexical.Name field

theorem ColumnKey.components (h : ColumnKey n owner field) :
    Vive.Identifier.qualified n = some (owner,field) :=
  Text.qualified_iff.mpr ⟨h.1, h.2.2.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)⟩

theorem ColumnKey.unique (h : ColumnKey n owner field) (k : ColumnKey n root label) :
    (owner,field) = (root,label) := Option.some.inj (h.components.symm.trans k.components)

theorem ColumnKey.not_plain (h : ColumnKey n owner field) (plain : Name n) : False := by
  have no := plain.excludes (c := '.') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  cases (Text.unqualified no).symm.trans h.components

theorem columnName_iff : Vive.SourceSlots.columnName s = true ↔ ∃ owner field, ColumnKey s owner field := by
  unfold Vive.SourceSlots.columnName
  constructor
  · intro test
    cases e : Vive.Identifier.qualified s with
    | none => simp [e] at test
    | some pair =>
      obtain ⟨root,key⟩ := pair
      simp only [e,Option.any,Bool.and_eq_true,Grammar.Lexical.name_iff] at test
      exact ⟨root,key,(Text.qualified_iff.mp e).1,test⟩
  · rintro ⟨root,key,h⟩
    simp only [h.components,Option.any,Bool.and_eq_true,Grammar.Lexical.name_iff]
    exact h.2

def vacancy (vacant : Bool) : List Char := if vacant then ['?'] else []

def SlotName (raw name : String) (vacant : Bool) : Prop :=
  Name name ∧ raw.toList = name.toList ++ vacancy vacant

private theorem plain (valid : Name name) : name.endsWith "?" = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have no := valid.excludes (c := '?') (by unfold Subsequent Initial; decide)
  obtain ⟨before,eq⟩ := (endsWith_iff name "?").mp bad
  rw [eq] at no
  exact no (List.mem_append.mpr (.inr (.head _)))

theorem storageSlotName_iff : storageSlotName raw = .ok (name,vacant) ↔ SlotName raw name vacant := by
  unfold storageSlotName SlotName
  rw [bind_iff]
  simp only [identifier_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨valid,rfl⟩,rfl,rfl⟩
    refine ⟨valid,?_⟩
    cases head : raw.endsWith "?"
    · simp [vacancy]
    · exact (endsWith_dropRight raw "?").mp head
  · rintro ⟨valid,eq⟩
    cases vacant with
    | false =>
      have same : raw = name := String.ext (by simpa [vacancy] using eq)
      subst raw
      simp [plain valid, valid]
    | true =>
      have suffix : raw.endsWith "?" := (endsWith_iff _ _).mpr ⟨_,eq⟩
      have base : raw.dropRight 1 = name := dropRight_of_append eq
      simp [suffix,base,valid]

end ViveProofs.CoreSyntax.Header
