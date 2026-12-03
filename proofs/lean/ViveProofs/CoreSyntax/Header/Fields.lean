-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Clauses
import ViveProofs.Grammar.Identifier

/-!
# Physical parameter declarations

A bare name denotes a vacant place with an inferred type. A declared
type makes the place live unless the name ends in a question mark or
the declaration says vacant. Group references and capability markers
are retained for later expansion. This is a grammar for the initial
header reader, before its type, group and grant names are resolved.
-/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source
open Vive.SourceSlots (storageSlotName identifier)

abbrev Name (n : String) := Grammar.Lexical.Name n true

theorem identifier_iff : identifier text = .ok name ↔ Name text ∧ name = text := by
  unfold identifier
  by_cases h : Vive.Identifier.valid text true
  · simp [h, Grammar.Lexical.name_iff _ _ |>.mp h, Name, eq_comm]
  · have no : ¬Name text := fun h' => h ((Grammar.Lexical.name_iff _ _).mpr h')
    simp [h, no]
    split <;> simp

def SlotName (raw name : String) (vacant : Bool) : Prop :=
  Name name ∧ vacant = raw.endsWith "?" ∧ name = (if vacant then raw.dropRight 1 else raw)

theorem storageSlotName_iff : storageSlotName raw = .ok (name,vacant) ↔ SlotName raw name vacant := by
  unfold storageSlotName SlotName
  rw [bind_iff]
  simp only [identifier_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨valid, rfl⟩, rfl, rfl⟩
    exact ⟨valid, rfl, rfl⟩
  · rintro ⟨valid, rfl, rfl⟩
    exact ⟨_, ⟨valid, rfl⟩, rfl, rfl⟩

/-- A prefix that is preserved verbatim in the entry frame. -/
def marker (token : String) (byValue : Bool) : Option Field :=
  if byValue then none
  else if token.startsWith "@" then some (.capability token)
  else if token.startsWith "%" then some (.group token)
  else none

def typed (name type : String) (vacant byValue : Bool) : Field :=
  if type = "vacant" then .slot ⟨name,none,false,byValue,none⟩
  else .slot ⟨name,some type,!vacant,byValue,none⟩

/-- Non-marker fields have at most one colon. -/
inductive Place (byValue : Bool) : List String → Field → Prop
  | bare (known : Name name) : Place byValue [name] (.slot ⟨name,none,false,byValue,none⟩)
  | typed (valid : SlotName raw name vacant) (nonempty : type.isEmpty = false) :
      Place byValue [raw,type] (Header.typed name type vacant byValue)

def EntryItem (token : String) (byValue : Bool) (out : Field) : Prop :=
  marker token byValue = some out ∨
    (marker token byValue = none ∧ Place byValue (token.splitOn ":") out)

private theorem marker_none : marker token byValue = none ↔
    (!byValue && token.startsWith "@") = false ∧ (!byValue && token.startsWith "%") = false := by
  cases byValue <;> cases a : token.startsWith "@" <;> cases g : token.startsWith "%" <;>
    simp [marker, a, g]

private theorem marked (h : marker token byValue = some out) : Signature.field token byValue = .ok out := by
  unfold marker at h
  cases byValue <;> simp at h
  cases cap : token.startsWith "@"
  · cases grp : token.startsWith "%" <;> simp [cap, grp] at h
    simp [Signature.field, cap, grp, h, pure, Except.pure, bind, Except.bind]
  · simp [cap] at h
    simp [Signature.field, cap, h, pure, Except.pure]

private theorem bare (h : marker token byValue = none) (shape : token.splitOn ":" = [n]) :
    Signature.field token byValue = .ok out ↔ Name n ∧ Field.slot ⟨n,none,false,byValue,none⟩ = out := by
  obtain ⟨cap,grp⟩ := marker_none.mp h
  simp [Signature.field, cap, grp, shape, bind_iff, identifier_iff, pure, Except.pure, and_assoc]

private theorem declared (h : marker token byValue = none) (shape : token.splitOn ":" = [raw,ty]) :
    Signature.field token byValue = .ok out ↔
      ∃ name vacant, SlotName raw name vacant ∧ ty.isEmpty = false ∧ typed name ty vacant byValue = out := by
  obtain ⟨cap,grp⟩ := marker_none.mp h
  by_cases no : ty = "vacant"
  · subst ty
    simp [Signature.field, cap, grp, shape, bind_iff, typed, storageSlotName_iff,
      show "vacant".isEmpty = false from rfl, pure, Except.pure]
  · cases empty : ty.isEmpty <;>
      simp [Signature.field, cap, grp, shape, empty, no, bind_iff, typed, storageSlotName_iff,
        pure, Except.pure, throw]

theorem field_iff : Signature.field token byValue = .ok out ↔ EntryItem token byValue out := by
  unfold EntryItem
  cases mark : marker token byValue with
  | some f => simp [marked mark]
  | none =>
    simp only [reduceCtorEq, true_and, false_or]
    constructor
    · intro read
      obtain ⟨cap,grp⟩ := marker_none.mp mark
      match shape : token.splitOn ":" with
      | [] | _::_::_::_ => simp [Signature.field, cap, grp, shape, throw] at read
      | [name] =>
        obtain ⟨valid,rfl⟩ := (bare mark shape).mp read
        exact .bare valid
      | [name,ty] =>
        obtain ⟨_,_,valid,nonempty,rfl⟩ := (declared mark shape).mp read
        exact .typed valid nonempty
    · intro place
      generalize shape : token.splitOn ":" = parts at place
      cases place with
      | bare valid => exact (bare mark shape).mpr ⟨valid,rfl⟩
      | typed valid nonempty => exact (declared mark shape).mpr ⟨_,_,valid,nonempty,rfl⟩

end ViveProofs.CoreSyntax.Header
