-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Lookup
import ViveProofs.CoreSyntax.Physical.Bytes.Ending
import ViveProofs.Wire.Decimal

/-! Extent substitution preserves exact slots and local record fields. A known
    layout and a record receiver of the same name are ambiguous. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields wordLiteral?)
open Header (Name bind_iff)

def Missing (ls : List ByteFields) (n : String) := ∀ l ∈ ls, l.name ≠ n

private theorem missing_iff {ls : List ByteFields} : ls.any (·.name == n) = false ↔ Missing ls n := by
  simp [Missing]

inductive Extent (ls : List ByteFields) (record : String → ByteFields.Receiver) (text : String) : String → Prop
  | plain (h : ¬∃ n, Owner text n) : Extent ls record text text
  | slot (owner : Owner text n) (rec_ : record n = .slot) : Extent ls record text text
  | member (owner : Owner text n) (rec_ : record n = .record) (absent : Missing ls n) : Extent ls record text text
  | literal (owner : Owner text n) (rec_ : record n = .layout) (value : Layout ls n l) : Extent ls record text (toString l.extent)

def clash (text : String) :=
  s!"'{text}' is ambiguous between a record field and a byte-layout extent. Rename the local record or use ref.field"

theorem ambiguous (own : Owner text n) (here : Layout ls n l) (recv : record n = .record) :
    ByteFields.extentWord ls record text = .error (clash text) := by
  obtain ⟨active,parts⟩ := owner_iff.mpr own
  have seen : ls.any (·.name == n) := List.any_eq_true.mpr ⟨l,here.mem,beq_iff_eq.mpr here.1⟩
  simp [ByteFields.extentWord,active,parts,recv,seen,clash]; rfl

private theorem skip (ordinary : ¬∃ n, Owner text n) : ByteFields.extentWord ls record text = .ok text := by
  by_cases yes : ByteFields.isExtent text
  · simp only [ByteFields.extentWord,yes,↓reduceIte]
    split
    · rename_i n parts
      exact (ordinary ⟨n,owner_iff.mp ⟨yes,parts⟩⟩).elim
    · rfl
  · simp [ByteFields.extentWord,yes]; rfl

theorem Extent.read (h : Extent ls record text out) : ByteFields.extentWord ls record text = .ok out := by
  cases h with
  | plain no => exact skip no
  | slot own recv =>
    obtain ⟨active,parts⟩ := owner_iff.mpr own
    simp [ByteFields.extentWord,active,parts,recv]; rfl
  | member own recv no =>
    obtain ⟨active,parts⟩ := owner_iff.mpr own
    simp [ByteFields.extentWord,active,parts,recv,missing_iff.mpr no]; rfl
  | literal own recv value =>
    obtain ⟨active,parts⟩ := owner_iff.mpr own
    simp [ByteFields.extentWord,active,parts,recv,named_iff.mpr value]; rfl

theorem extent (h : ByteFields.extentWord ls record text = .ok out) : Extent ls record text out := by
  by_cases yes : ∃ n, Owner text n
  · obtain ⟨n,own⟩ := yes
    obtain ⟨active,parts⟩ := owner_iff.mpr own
    cases recv : record n with
    | slot =>
      have form : Extent ls record text text := .slot own recv
      cases Except.ok.inj (form.read.symm.trans h)
      exact form
    | record =>
      by_cases seen : ls.any (·.name == n)
      · simp [ByteFields.extentWord,active,parts,recv,seen] at h; contradiction
      · have form : Extent ls record text text := .member own recv (missing_iff.mp (Bool.eq_false_iff.mpr seen))
        cases Except.ok.inj (form.read.symm.trans h)
        exact form
    | layout =>
      simp [ByteFields.extentWord,active,parts,recv,bind_iff,pure,Except.pure] at h
      obtain ⟨l,known,rfl⟩ := h
      exact .literal own recv (named_iff.mp known)
  · cases Except.ok.inj ((skip yes).symm.trans h)
    exact .plain yes

theorem extent_iff : ByteFields.extentWord ls record text = .ok out ↔ Extent ls record text out := ⟨extent,Extent.read⟩

theorem Extent.unchanged (h : ¬Ending s) : Extent ls record s s := .plain (fun ⟨_,own⟩ => h own.1)

theorem owner_of_symbol (valid : Header.Symbol s) : Owner (s ++ ".extent") s := by
  have ne : s.toList ≠ [] := fun h => valid.nonempty (String.ext h)
  have eq : s ++ ".extent" = s ++ "." ++ "extent" := by rw [String.append_assoc]; rfl
  rw [eq]
  exact ⟨⟨_,ne,rfl⟩,rfl⟩

theorem Collection.owner (h : Collection rows ls) (m : l ∈ ls) : Owner (l.name ++ ".extent") l.name :=
  let ⟨_,_,decl⟩ := h.member.mp m
  owner_of_symbol decl.key

theorem Collection.extent (h : Collection rows ls) (m : l ∈ ls) (recv : record l.name = .layout) :
    Extent ls record (l.name ++ ".extent") (toString l.extent) :=
  .literal (h.owner m) recv (h.layout m)

theorem Collection.field_plain (h : Collection rows ls) (m : l ∈ ls) (field : f ∈ l.fields) :
    ¬Ending (l.name ++ "." ++ f.name) := by
  obtain ⟨_,_,d⟩ := h.member.mp m
  exact fun ending => (d.fits field).1 ((qualify d.key (d.member_name field)).last_field ending)

theorem rendered (w : UInt64) : wordLiteral? (toString w) = .ok (some w) := by
  apply word_iff.mpr
  left
  apply (Text.toNat_iff _).mp
  exact (Wire.Numeral.rendered w.toNat).parse

end ViveProofs.CoreSyntax.Physical.Bytes
