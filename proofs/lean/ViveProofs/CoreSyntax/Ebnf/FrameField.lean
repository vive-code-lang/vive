-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Frame.Selection

/-! The maintained named-frame grammar, with field and reference
    spellings packed into the corresponding physical source words. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Grammar.Rule (token literal ref many)
open Header (Name)
open Vive.SourceSlots (Field)
local infixr:50 " ∥ " => Rule.alt
local infixr:60 " ⋅ " => Rule.seq

private abbrev id_ := token "NAME"
private abbrev nl := token "NL"

def frameField := id_ ⋅ Rule.optional (literal ":" ⋅ token "TYPE-ARG")
def frameRef := literal "%" ⋅ id_ ⋅ many (literal "." ⋅ id_)
def clause := (literal "expose" ⋅ many id_ ∥ literal "state" ⋅ id_ ⋅ many id_) ⋅ nl
def frameBody := literal "frame" ⋅ id_ ⋅ ref "field" ⋅ many (ref "field") ⋅ nl ⋅ many (ref "frame-clause")

def frameDecl := Rule.optional (literal "pub") ⋅ frameBody

structure FrameRules (g : Rules) : Prop where
  field : g.lookup "field" = some frameField
  group : g.lookup "frame-ref" = some frameRef
  line : g.lookup "frame-clause" = some clause
  decl : g.lookup "frame" = some frameDecl

instance : Decidable (FrameRules g) :=
  decidable_of_iff (g.lookup "field" = some frameField ∧
    g.lookup "frame-ref" = some frameRef ∧ g.lookup "frame-clause" = some clause ∧ g.lookup "frame" = some frameDecl)
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.field,h.group,h.line,h.decl⟩⟩

namespace FrameRules

def FieldWords (ws : List String) (f : Field) :=
  Name f.name ∧ ((ws = [f.name] ∧ f.type = none) ∨
    ∃ ty, ws = [f.name,":",ty] ∧ Schemas.Storage ty ∧ f.type = Schemas.declared ty)

theorem field_iff (r : FrameRules g) : Accepts g (ref "field") ws ↔ ∃ f, FieldWords ws f := by
  rw [reference r.field,frameField,name_first]
  simp only [optional,keyword,token_iff,vocabulary,isOk_iff,Types.read_iff]
  constructor
  · rintro ⟨n,rest,rfl,name_,bare | ⟨_,rfl,ty,rfl,valid⟩⟩
    · subst rest; exact ⟨⟨n,none⟩,name_,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨n,Schemas.declared ty⟩,name_,.inr ⟨ty,rfl,valid,rfl⟩⟩
  · rintro ⟨f,valid,⟨rfl,_⟩ | ⟨ty,rfl,ok,_⟩⟩
    · exact ⟨_,_,rfl,valid,.inl rfl⟩
    · exact ⟨_,_,rfl,valid,.inr ⟨_,rfl,_,rfl,ok⟩⟩

theorem tag (name ty : String) : pack [name,":",ty] = name ++ ":" ++ ty := by
  apply String.ext; simp [pack]

theorem packed : (∃ ts, FieldWords ts f ∧ w = pack ts) ↔ Schemas.Spells w f := by
  constructor
  · rintro ⟨_,⟨valid,⟨rfl,none_⟩ | ⟨ty,rfl,ok,e⟩⟩,rfl⟩
    · exact ⟨valid,.inl ⟨pack_one _,none_⟩⟩
    · exact ⟨valid,.inr ⟨ty,tag ..,ok,e⟩⟩
  · rintro ⟨valid,⟨rfl,none_⟩ | ⟨ty,rfl,ok,e⟩⟩
    · exact ⟨_,⟨valid,.inl ⟨rfl,none_⟩⟩,(pack_one _).symm⟩
    · exact ⟨_,⟨valid,.inr ⟨ty,rfl,ok,e⟩⟩,(tag ..).symm⟩

theorem packed_field_iff (r : FrameRules g) : Packed g (ref "field") s ↔ ∃ f, Vive.SourceSlots.parse s = .ok f := by
  simp only [Packed,field_iff r,Schemas.parse_iff,←packed]
  constructor
  · rintro ⟨_,⟨_,match_⟩,eq⟩; exact ⟨_,_,match_,eq⟩
  · rintro ⟨_,_,match_,eq⟩; exact ⟨_,⟨_,match_⟩,eq⟩

end FrameRules
end ViveProofs.CoreSyntax.Ebnf

