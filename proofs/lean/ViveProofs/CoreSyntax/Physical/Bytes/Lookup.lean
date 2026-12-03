-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Collection

/-! A qualified byte access names a layout and a field. Lookup
    selects the first matching declaration in source order. The
    linked frontend establishes uniqueness at each level. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields ByteField)
open Header (Name bind_iff)

def Found (key : α → String) (items : List α) (name : String) (x : α) :=
  key x = name ∧ ∃ left right, items = left ++ x :: right ∧ ∀ a ∈ left, key a ≠ name

theorem found_iff : List.find? (fun y => key y == n) xs = some x ↔ Found key xs n x := by
  simp [List.find?_eq_some_iff_append,Found]

theorem Found.mem (h : Found key xs n x) : x ∈ xs := by
  obtain ⟨_,_,_,rfl,_⟩ := h
  simp

theorem Found.of_mem {key : α → String} {xs : List α} (m : x ∈ xs)
    (unique : ∀ y ∈ xs, key y = key x → y = x) : Found key xs (key x) x := by
  cases hit : xs.find? (fun y => key y == key x) with
  | none =>
    have h := List.find?_eq_none.mp hit x m
    simp at h
  | some y =>
    have known := found_iff.mp hit
    have eq := unique y known.mem known.1
    subst y
    exact known

abbrev Layout := Found ByteFields.name
abbrev Place := Found ByteField.name

theorem named_iff : ByteFields.named layouts n = .ok l ↔ Layout layouts n l := by
  unfold Layout
  rw [←found_iff]
  unfold ByteFields.named
  cases layouts.find? (·.name == n) <;> simp [pure,Except.pure]

theorem Collection.layout (h : Collection rows ls) (m : l ∈ ls) : Layout ls l.name l :=
  Found.of_mem m (fun _ known same => h.unique known m same)

theorem ByteDeclaration.place (h : ByteDeclaration words l) (m : f ∈ l.fields) : Place l.fields f.name f :=
  Found.of_mem m (fun _ known same => h.by_name known m same)

theorem ByteDeclaration.key (h : ByteDeclaration words l) : Name l.name :=
  let ⟨_,_,_,n,_⟩ := h; n

theorem ByteDeclaration.member_name (h : ByteDeclaration words l) (mem : f ∈ l.fields) : Name f.name := by
  obtain ⟨_,_,_,_,_,_,rows⟩ := h
  obtain ⟨_,_,spell⟩ := rows.entries.right mem
  exact spell.1

theorem Pair.contains (p : Pair text sep a b) : text.contains sep := by
  rw [Text.contains_iff,p.1]
  change sep ∈ (a.toList ++ [sep]) ++ b.toList
  simp

theorem plain (h : Name s) : '.' ∉ s.toList :=
  h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem qualify (a : Name name) (b : Name field) : Pair (name ++ "." ++ field) '.' name field :=
  ⟨rfl,plain a,plain b⟩

inductive Address (ls : List ByteFields) (text : String) : Option ByteField → Prop
  | ordinary (h : ¬∃ a b, Pair text '.' a b) : Address ls text none
  | field (p : Pair text '.' a b) (layout : Layout ls a l) (place : Place l.fields b f) : Address ls text (some f)

theorem Address.read (h : Address ls text out) : ByteFields.field? ls text = .ok out := by
  cases h with
  | ordinary no =>
    by_cases mark : text.contains '.'
    · simp only [ByteFields.field?,mark,↓reduceIte,pure_bind]
      split
      · rename_i a b parts
        exact (no ⟨a,b,pair_iff.mp parts⟩).elim
      · rfl
    · simp [ByteFields.field?,mark]; rfl
  | field p l f =>
    have hit := pair_iff.mpr p
    have parts : text.splitOn "." = _ := hit
    simp [ByteFields.field?,p.contains,parts,named_iff.mpr l,found_iff.mpr f,bind,Except.bind,pure,Except.pure]

theorem address (h : ByteFields.field? ls text = .ok out) : Address ls text out := by
  by_cases mark : text.contains '.'
  · simp only [ByteFields.field?,mark,↓reduceIte,pure_bind] at h
    split at h
    · rename_i a b parts
      obtain ⟨layout,known,tail⟩ := bind_iff.mp h
      try dsimp only at tail
      split at tail
      · rename_i f hit
        cases tail
        exact .field (pair_iff.mp parts) (named_iff.mp known) (found_iff.mp hit)
      · cases tail
    · rename_i no
      cases h
      exact .ordinary (fun ⟨a,b,parts⟩ => no a b (pair_iff.mpr parts))
  · simp [ByteFields.field?,mark] at h
    cases h
    exact .ordinary (fun ⟨_,_,p⟩ => mark p.contains)

theorem address_iff : ByteFields.field? ls text = .ok out ↔ Address ls text out := ⟨address,Address.read⟩

theorem Collection.address (h : Collection rows ls) (m : l ∈ ls) (field : f ∈ l.fields) :
    Address ls (l.name ++ "." ++ f.name) (some f) := by
  obtain ⟨_,_,d⟩ := h.member.mp m
  exact .field (qualify d.key (d.member_name field)) (h.layout m) (d.place field)

end ViveProofs.CoreSyntax.Physical.Bytes
