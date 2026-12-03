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
open Vive.System (Kind)
local infixr:50 " ∥ " => Rule.alt
local infixr:60 " ⋅ " => Rule.seq

private abbrev id_ := token "NAME"
private abbrev nl := token "NL"

def placeKind := literal "vacant" ∥ literal "word" ∥ literal "owner"
def frameField := id_ ⋅ Rule.optional (literal ":" ⋅ ref "kind")
def frameRef := literal "%" ⋅ id_ ⋅ Rule.optional (literal "." ⋅ id_)
def clause := (literal "expose" ⋅ many id_ ∥ literal "state" ⋅ id_ ⋅ many id_) ⋅ nl
def frameDecl := literal "frame" ⋅ id_ ⋅ ref "field" ⋅ many (ref "field") ⋅ nl ⋅ many (ref "frame-clause") ⋅ literal "end" ⋅ nl

structure FrameRules (g : Rules) : Prop where
  kind : g.lookup "kind" = some placeKind
  field : g.lookup "field" = some frameField
  group : g.lookup "frame-ref" = some frameRef
  line : g.lookup "frame-clause" = some clause
  decl : g.lookup "frame" = some frameDecl

instance : Decidable (FrameRules g) :=
  decidable_of_iff (g.lookup "kind" = some placeKind ∧ g.lookup "field" = some frameField ∧
    g.lookup "frame-ref" = some frameRef ∧ g.lookup "frame-clause" = some clause ∧ g.lookup "frame" = some frameDecl)
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.kind,h.field,h.group,h.line,h.decl⟩⟩

namespace FrameRules

theorem kind_iff (r : FrameRules g) : Accepts g (ref "kind") ws ↔ ∃ k, ws = [Schemas.kind k] := by
  simp only [reference r.kind,placeKind,choice,literal_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.vacant,rfl⟩
    · exact ⟨.word,rfl⟩
    · exact ⟨.owner,rfl⟩
  · rintro ⟨k,rfl⟩; cases k <;> simp [Schemas.kind]

def FieldWords (ws : List String) (f : Field) :=
  Name f.name ∧ ((ws = [f.name] ∧ f.kind = .vacant) ∨ ws = [f.name,":",Schemas.kind f.kind])

theorem field_iff (r : FrameRules g) : Accepts g (ref "field") ws ↔ ∃ f, FieldWords ws f := by
  rw [reference r.field,frameField,name_first]
  simp only [optional,keyword,kind_iff r]
  constructor
  · rintro ⟨n,rest,rfl,name_,bare | ⟨_,rfl,k,rfl⟩⟩
    · subst rest; exact ⟨⟨n,.vacant⟩,name_,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨n,k⟩,name_,.inr rfl⟩
  · rintro ⟨f,valid,⟨rfl,_⟩ | rfl⟩
    · exact ⟨_,_,rfl,valid,.inl rfl⟩
    · exact ⟨_,_,rfl,valid,.inr ⟨_,rfl,_,rfl⟩⟩

private theorem tag (name : String) (k : Kind) : pack [name,":",Schemas.kind k] = name ++ ":" ++ Schemas.kind k := by
  apply String.ext; simp [pack]

theorem packed : (∃ ts, FieldWords ts f ∧ w = pack ts) ↔ Schemas.Spells w f := by
  constructor
  · rintro ⟨_,⟨valid,⟨rfl,k⟩ | rfl⟩,rfl⟩
    · exact ⟨valid,.inl ⟨pack_one _,k⟩⟩
    · exact ⟨valid,.inr (tag ..)⟩
  · rintro ⟨valid,⟨rfl,k⟩ | rfl⟩
    · exact ⟨_,⟨valid,.inl ⟨rfl,k⟩⟩,(pack_one _).symm⟩
    · exact ⟨_,⟨valid,.inr rfl⟩,(tag ..).symm⟩

theorem packed_field_iff (r : FrameRules g) : Packed g (ref "field") s ↔ ∃ f, Vive.SourceSlots.parse s = .ok f := by
  simp only [Packed,field_iff r,Schemas.parse_iff,←packed]
  constructor
  · rintro ⟨_,⟨_,match_⟩,eq⟩; exact ⟨_,_,match_,eq⟩
  · rintro ⟨_,_,match_,eq⟩; exact ⟨_,⟨_,match_⟩,eq⟩

end FrameRules
end ViveProofs.CoreSyntax.Ebnf

