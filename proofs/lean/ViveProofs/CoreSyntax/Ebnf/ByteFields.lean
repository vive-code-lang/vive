-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Declaration
import ViveProofs.CoreSyntax.Ebnf.ByteLayout

/-! A bytefields declaration uses five EBNF terminals per packed
    field and one terminal per header word. The terminal blocks
    reproduce the original words when repacked. -/
namespace ViveProofs.CoreSyntax.Ebnf.ByteRules
open Grammar (Rules Rule)
open Grammar.Rule (token literal ref many)
open Vive.Core (ByteField ByteFields)
open Types (Each)
open Physical (Numeral)
local infixr:60 " ⋅ " => Rule.seq

private theorem more (link : ByteRules g) (h : Each Field parts fs) :
    Accepts g (many (ref "byte-field")) parts.flatten := by
  induction h with
  | nil => exact .nil
  | cons f _ ih => exact .more ((field_iff link).mpr ⟨_,f⟩) ih

private theorem groups_of_many (link : ByteRules g) (h : Accepts g (many (ref "byte-field")) ws) :
    ∃ groups fs, Each Field groups fs ∧ groups.flatten = ws := by
  generalize eq : many (ref "byte-field") = r at h
  induction h with
  | nil => exact ⟨[],[],.nil,rfl⟩
  | more first _ _ ih =>
    cases eq
    obtain ⟨f,e⟩ := (field_iff link).mp first
    obtain ⟨_,_,fs,rfl⟩ := ih rfl
    exact ⟨_,_,.cons e fs,rfl⟩
  | _ => cases eq

private theorem oneOrMore (link : ByteRules g) :
    Accepts g (ref "byte-field" ⋅ many (ref "byte-field") ⋅ token "NL") ws ↔
      ∃ groups fs, groups ≠ [] ∧ Each Field groups fs ∧ ws = groups.flatten ++ ["\n"] := by
  simp only [sequence,newline_iff]
  constructor
  · rintro ⟨_,_,rfl,head,_,_,rfl,tail,rfl⟩
    obtain ⟨_,e⟩ := (field_iff link).mp head
    obtain ⟨_,_,fs,rfl⟩ := groups_of_many link tail
    exact ⟨_,_,List.cons_ne_nil _ _,.cons e fs,by simp⟩
  · rintro ⟨_,_,ne,fs,rfl⟩
    cases fs with
    | nil => contradiction
    | cons head tail =>
      exact ⟨_,_,by simp,(field_iff link).mpr ⟨_,head⟩,_,_,rfl,more link tail,rfl⟩

def terminals (name count : String) (groups : List (List String)) :=
  "bytefields" :: name :: count :: (groups.flatten ++ ["\n"])

def words (name count : String) (groups : List (List String)) :=
  "bytefields" :: name :: count :: groups.map pack

def Notation (count : String) (groups : List (List String)) (out : ByteFields) :=
  Header.Symbol out.name ∧ Numeral count out.extent.toNat ∧ groups ≠ [] ∧ Each Field groups out.fields

theorem notation_iff (link : ByteRules g) : Accepts g (ref "storage-bytefields") ts ↔
    ∃ marker count groups out, ts = marker ++ terminals out.name count groups ∧
      (marker = [] ∨ marker = ["pub"]) ∧ Notation count groups out := by
  rw [reference link.decl,byteFields,sequence]
  simp only [optional,literal_iff,keyword,symbol_first]
  have rhs {r} : Accepts g (token "WORD-LITERAL" ⋅ ref "byte-field" ⋅ many (ref "byte-field") ⋅ token "NL") r ↔
      ∃ count size groups fs, Numeral count (UInt64.toNat size) ∧ groups ≠ [] ∧ Each Field groups fs ∧
        r = count :: (groups.flatten ++ ["\n"]) := by
    rw [sequence]
    simp only [oneOrMore link,word_literal_iff]
    constructor
    · rintro ⟨_,_,rfl,⟨_,_,rfl,sz⟩,_,_,ne,fields,rfl⟩; exact ⟨_,_,_,_,sz,ne,fields,rfl⟩
    · rintro ⟨count,_,_,_,sz,ne,fields,rfl⟩; exact ⟨[count],_,rfl,⟨_,_,rfl,sz⟩,_,_,ne,fields,rfl⟩
  simp only [rhs]
  constructor
  · rintro ⟨marker,_,rfl,vis,_,rfl,n,_,rfl,valid,lit,size,groups,fs,sz,ne,entries,rfl⟩
    exact ⟨marker,lit,groups,⟨n,size,fs⟩,rfl,vis,valid,sz,ne,entries⟩
  · rintro ⟨marker,lit,gs,out,rfl,vis,valid,sz,ne,entries⟩
    exact ⟨marker,_,rfl,vis,_,rfl,out.name,_,rfl,valid,lit,out.extent,gs,_,sz,ne,entries,rfl⟩

private theorem splitFields (h : Each Physical.Bytes.Entry ws fs) :
    ∃ gs, gs.map pack = ws ∧ Each Field gs fs := by
  induction h with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons head _ ih =>
    obtain ⟨g,body,rfl⟩ := unpack head
    obtain ⟨gs,rfl,fields⟩ := ih
    exact ⟨g::gs,rfl,.cons body fields⟩

private theorem packedFields (h : Each Field parts fs) : Each Physical.Bytes.Entry (parts.map pack) fs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.entry ih

def Checked (g : Rules) (source : List String) (out : ByteFields) :=
  ∃ lit groups, source = words out.name lit groups ∧ Notation lit groups out ∧
    Accepts g (ref "storage-bytefields") (terminals out.name lit groups) ∧
    (∀ f ∈ out.fields, Physical.Bytes.Fits out.extent f) ∧ out.fields.Pairwise Physical.Bytes.Separate

/-- Exact parser admission ties the EBNF terminals to their original
    physical words and checks the in-bounds, disjoint field intervals. -/
theorem bytefields_iff (link : ByteRules g) : ByteFields.parse source = .ok out ↔ Checked g source out := by
  rw [Physical.Bytes.bytefields_iff]
  constructor
  · rintro ⟨lit,_,rfl,key,num,ne,⟨fs,fits,sep⟩⟩
    obtain ⟨gs,rfl,slots⟩ := splitFields fs
    have note : Notation lit gs out := ⟨key,num,by simpa using ne,slots⟩
    exact ⟨lit,gs,rfl,note,(notation_iff link).mpr ⟨[],lit,gs,out,rfl,.inl rfl,note⟩,fits,sep⟩
  · rintro ⟨lit,gs,rfl,⟨key,num,ne,fs⟩,_,fits,sep⟩
    exact ⟨lit,gs.map pack,rfl,key,num,by simp [ne],⟨packedFields fs,fits,sep⟩⟩

end ViveProofs.CoreSyntax.Ebnf.ByteRules
