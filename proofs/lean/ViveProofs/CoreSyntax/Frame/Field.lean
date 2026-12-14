-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots
import ViveProofs.CoreSyntax.Header.Fields
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Pattern
import ViveProofs.Text.Join

/-! Field names and type annotations use the ordinary lexical rules. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.SourceSlots (Field parse)
open Header (Name identifier_iff bind_iff spelling_none spelling_some)
open Vive.Source (annotation?)

abbrev Storage (ty : String) := ∃ tree, Types.Form ty tree

def declared (ty : String) := if ty = "vacant" then none else some ty

def Spells (token : String) (f : Field) :=
  Name f.name ∧ ((token = f.name ∧ f.type = none) ∨
    ∃ ty, token = f.name ++ ":" ++ ty ∧ Storage ty ∧ f.type = declared ty)

theorem no_colon (valid : Name n) : ':' ∉ n.toList :=
  valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem split_typed (valid : Name n) (ty : String) :
    (n ++ ":" ++ ty).splitOn ":" = n :: ty.splitOn ":" := by
  apply (Text.splitOn_iff _ ':').mpr
  simpa using Text.Delimited.more (no_colon valid) ((Text.splitOn_iff ty ':').mp rfl)

private theorem bare_field (hit : annotation? s = none) :
    parse s = .ok f ↔ Name s ∧ f = ⟨s,none⟩ := by
  simp [parse,hit,identifier_iff,bind_iff,pure,Except.pure,and_assoc]
  exact fun _ => eq_comm

private theorem typed_field (hit : annotation? s = some (raw,ty)) :
    parse s = .ok f ↔ Name raw ∧ Storage ty ∧ f = ⟨raw,declared ty⟩ := by
  simp [parse,hit,identifier_iff,bind_iff,Types.read_iff,Storage,declared,pure,Except.pure,and_assoc]
  exact fun _ _ _ => eq_comm

theorem parse_iff : parse token = .ok f ↔ Spells token f := by
  constructor
  · intro ok
    cases hit : annotation? token with
    | none =>
      obtain ⟨valid,rfl⟩ := (bare_field hit).mp ok
      exact ⟨valid,.inl ⟨rfl,rfl⟩⟩
    | some pair =>
      obtain ⟨raw,ty⟩ := pair
      obtain ⟨valid,kind,rfl⟩ := (typed_field hit).mp ok
      have whole : token = raw ++ ":" ++ ty := String.ext (by simpa [List.append_assoc] using (spelling_some.mp hit).1)
      exact ⟨valid,.inr ⟨_,whole,kind,rfl⟩⟩
  · rintro ⟨valid,⟨rfl,decl⟩ | ⟨ty,rfl,kind,decl⟩⟩
    · exact (bare_field ((spelling_none _).mpr (no_colon valid))).mpr ⟨valid,by rw [←decl]⟩
    · have hit : annotation? (f.name ++ ":" ++ ty) = some (f.name,ty) :=
        spelling_some.mpr ⟨by simp [List.append_assoc],no_colon valid⟩
      exact (typed_field hit).mpr ⟨valid,kind,by rw [←decl]⟩

end ViveProofs.CoreSyntax.Schemas
