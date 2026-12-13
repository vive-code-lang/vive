-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.CoreSyntax.Physical.Bytes.Fields
import ViveProofs.CoreSyntax.Unicode.Sentence

/-! Each bytefields declaration has a name, an extent and a nonempty
    set of fields in authored order. The word reader and the physical
    scalar tokenizer recognize precisely this declaration grammar. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields ByteField)
open Header (Symbol declaration_iff bind_iff)
open Unicode (Sentence)
open Vive.Source (tokens)

def ByteDeclaration (words : List String) (result : ByteFields) :=
  ∃ count entries, words = "bytefields" :: result.name :: count :: entries ∧
    Symbol result.name ∧ Numeral count result.extent.toNat ∧ entries ≠ [] ∧ Fields result.extent entries result.fields

theorem ByteDeclaration.read (decl : ByteDeclaration words result) : ByteFields.parse words = .ok result := by
  obtain ⟨size,entries,rfl,name,n,more,fields⟩ := decl
  have id := declaration_iff.mpr ⟨name,rfl⟩
  have extent := literal_iff.mpr n
  have body := (fields_iff (name := result.name) (out := result.fields.reverse) entries).mpr (by simpa using fields)
  simp [ByteFields.parse,id,extent,more,body,bind,Except.bind,pure,Except.pure]

theorem bytefields (read : ByteFields.parse words = .ok result) : ByteDeclaration words result := by
  unfold ByteFields.parse at read
  split at read
  case h_2 => contradiction
  rename_i key size entries
  simp only [bind_iff,declaration_iff,literal_iff] at read
  obtain ⟨_,⟨valid,rfl⟩,extent,num,h⟩ := read
  by_cases more : entries = []
  · simp [more,bind,Except.bind] at h
  · simp [more,bind_iff,fields_iff,pure,Except.pure] at h
    obtain ⟨_,head,rfl⟩ := h
    exact ⟨size,entries,rfl,valid,num,more,head⟩

theorem bytefields_iff : ByteFields.parse words = .ok result ↔ ByteDeclaration words result :=
  ⟨bytefields,ByteDeclaration.read⟩

theorem source_iff : ByteFields.parse (tokens text) = .ok result ↔
    ∃ words, Sentence text.toList words ∧ ByteDeclaration words result := by
  constructor
  · intro read; exact ⟨_,(Unicode.tokens_iff text).mp rfl,bytefields read⟩
  · rintro ⟨_,s,b⟩; rw [(Unicode.tokens_iff text).mpr s]; exact b.read

theorem ByteDeclaration.nonempty (h : ByteDeclaration words result) : result.fields ≠ [] := by
  obtain ⟨_,entries,_,_,_,more,fields⟩ := h
  intro empty
  rw [empty] at fields
  cases fields.entries
  exact more rfl

theorem ByteDeclaration.fits (h : ByteDeclaration words result) (m : f ∈ result.fields) :
    Fits result.extent f := by
  obtain ⟨_,_,_,_,_,_,fields⟩ := h
  exact fields.fits f m

theorem ByteDeclaration.separate (h : ByteDeclaration words result) : result.fields.Pairwise Separate := by
  obtain ⟨_,_,_,_,_,_,fields⟩ := h
  exact fields.separate

theorem ByteDeclaration.names (h : ByteDeclaration words result) : (result.fields.map ByteField.name).Nodup :=
  List.pairwise_map.mpr (h.separate.imp (fun s => s.1))

private theorem pair (h : List.Pairwise Separate fs) (one : a ∈ fs) (two : b ∈ fs) : a = b ∨ Separate a b := by
  induction h with
  | nil => cases one
  | cons head _ ih =>
    rcases List.mem_cons.mp one with rfl | x <;> rcases List.mem_cons.mp two with rfl | y
    · exact .inl rfl
    · exact .inr (head b y)
    · exact .inr ((head a x).symm)
    · exact ih x y

theorem ByteDeclaration.by_name (h : ByteDeclaration words result)
    (one : a ∈ result.fields) (two : b ∈ result.fields) (same : a.name = b.name) : a = b := by
  rcases pair h.separate one two with eq | other
  · exact eq
  · exact (other.1 same).elim

/-- Every occupied byte belongs to precisely one declared field. -/
theorem ByteDeclaration.by_byte (h : ByteDeclaration words result)
    (one : a ∈ result.fields) (two : b ∈ result.fields) (x : Occupies a i) (y : Occupies b i) : a = b := by
  rcases pair h.separate one two with eq | other
  · exact eq
  · exact (other.disjoint x y).elim

end ViveProofs.CoreSyntax.Physical.Bytes
