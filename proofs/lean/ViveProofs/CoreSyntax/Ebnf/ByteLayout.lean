-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Packed
import ViveProofs.CoreSyntax.Physical.Bytes.Field

/-! Connect compact physical name:layout@offset fields and unsigned
    operands to the typed-storage grammar in the Core reference. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Grammar.Rule (token literal ref many)
open Vive.Core (ByteLayout ByteField wordLiteral?)
open Physical (Numeral)
open Physical.Bytes (Entry)
local infixr:50 " ∥ " => Rule.alt
local infixr:60 " ⋅ " => Rule.seq

def byteLayout := literal "u8" ∥ literal "u16le" ∥ literal "u16be" ∥ literal "u24le" ∥ literal "u24be" ∥
  literal "u32le" ∥ literal "u32be" ∥ literal "u48le" ∥ literal "u48be" ∥ literal "u64le" ∥ literal "u64be"

def byteField := token "NAME" ⋅ literal ":" ⋅ ref "byte-layout" ⋅ literal "@" ⋅ token "WORD-LITERAL"

def byteFields := Rule.optional (literal "pub") ⋅ literal "bytefields" ⋅ token "SYMBOL" ⋅ token "WORD-LITERAL" ⋅ ref "byte-field" ⋅
  many (ref "byte-field") ⋅ token "NL"

structure ByteRules (g : Rules) : Prop where
  layout : g.lookup "byte-layout" = some byteLayout
  field : g.lookup "byte-field" = some byteField
  decl : g.lookup "storage-bytefields" = some byteFields

instance : Decidable (ByteRules g) :=
  decidable_of_iff (g.lookup "byte-layout" = some byteLayout ∧ g.lookup "byte-field" = some byteField ∧
    g.lookup "storage-bytefields" = some byteFields)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.layout,h.field,h.decl⟩⟩

theorem word_literal_iff : Accepts g (token "WORD-LITERAL") ws ↔ ∃ text w, ws = [text] ∧ Numeral text (UInt64.toNat w) := by
  constructor
  · intro h
    cases h with
    | token ok =>
      change (if let .ok (some _) := wordLiteral? _ then true else false) = true at ok
      split at ok
      · rename_i _ eq
        exact ⟨_,_,rfl,Physical.word_iff.mp eq⟩
      · contradiction
  · rintro ⟨s,w,rfl,value⟩
    apply Grammar.Derives.token
    simp [vocabulary,Physical.word_iff.mpr value]

theorem newline_iff : Accepts g (token "NL") ws ↔ ws = ["\n"] := by
  constructor
  · intro h
    cases h with
    | token ok =>
      change (_ == "\n") = true at ok
      rw [eq_of_beq ok]
  · rintro rfl; exact .token rfl

namespace ByteRules

theorem layout_iff (link : ByteRules g) : Accepts g (ref "byte-layout") ws ↔
    ∃ text layout, ws = [text] ∧ ByteLayout.parse text = .ok layout := by
  rw [reference link.layout]
  simp only [byteLayout,choice,literal_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_,_,rfl,rfl⟩
  · rintro ⟨_,_,rfl,read⟩
    unfold ByteLayout.parse at read
    split at read <;> first | contradiction | simp

private theorem layout_first (link : ByteRules g) :
    Accepts g (ref "byte-layout" ⋅ r) ws ↔ ∃ layout rest, ws = ByteLayout.spelling layout :: rest ∧ Accepts g r rest := by
  rw [sequence]
  simp only [layout_iff link,Physical.Bytes.layout_iff]
  constructor
  · rintro ⟨_,_,rfl,⟨_,k,rfl,rfl⟩,h⟩; exact ⟨k,_,rfl,h⟩
  · rintro ⟨k,_,rfl,h⟩; exact ⟨[k.spelling],_,rfl,⟨_,k,rfl,rfl⟩,h⟩

def components (f : ByteField) (n : String) := [f.name,":",f.layout.spelling,"@",n]

def Field (ws : List String) (f : ByteField) :=
  Header.Name f.name ∧ ∃ n, Numeral n f.offset.toNat ∧ ws = components f n

theorem field_iff (link : ByteRules g) : Accepts g (ref "byte-field") ws ↔ ∃ f, Field ws f := by
  rw [reference link.field,byteField,name_first]
  simp only [keyword,layout_first link,word_literal_iff]
  constructor
  · rintro ⟨name,_,rfl,valid,_,rfl,layout,_,rfl,_,rfl,lit,n,rfl,value⟩
    exact ⟨⟨name,n,layout⟩,valid,lit,value,rfl⟩
  · rintro ⟨f,name,lit,num,rfl⟩
    exact ⟨_,_,rfl,name,_,rfl,f.layout,_,rfl,_,rfl,_,_,rfl,num⟩

theorem packed (f : ByteField) (n : String) :
    pack (components f n) = f.name ++ ":" ++ f.layout.spelling ++ "@" ++ n := by
  apply String.ext
  simp [pack,components,String.data_append]

theorem Field.entry (h : Field ws f) : Entry (pack ws) f := by
  obtain ⟨name,lit,value,rfl⟩ := h
  exact ⟨name,lit,value,packed ..⟩

theorem unpack (h : Entry s f) : ∃ ws, Field ws f ∧ s = pack ws := by
  obtain ⟨key,lit,num,rfl⟩ := h
  exact ⟨components f lit,⟨key,lit,num,rfl⟩,(packed ..).symm⟩

theorem packed_field_iff (link : ByteRules g) : Packed g (ref "byte-field") s ↔ ∃ f, Entry s f := by
  constructor
  · rintro ⟨_,rule,rfl⟩
    obtain ⟨f,body⟩ := (field_iff link).mp rule
    exact ⟨f,body.entry⟩
  · rintro ⟨_,h⟩
    obtain ⟨ws,body,eq⟩ := unpack h
    exact ⟨ws,(field_iff link).mpr ⟨_,body⟩,eq⟩

end ByteRules
end ViveProofs.CoreSyntax.Ebnf
