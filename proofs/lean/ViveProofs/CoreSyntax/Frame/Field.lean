-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots
import ViveProofs.CoreSyntax.Header.Fields
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Pattern
import ViveProofs.Text.Join

/-! Field names and type annotations use the ordinary lexical rules. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.SourceSlots (Field parse)
open Header (Name identifier_iff bind_iff spelling_some)
open Vive.Source (annotation?)

abbrev Storage (ty : String) := ∃ tree, Types.Form ty tree

def declared (ty : String) := if ty = "vacant" then none else some ty

def Spells (token : String) (f : Field) :=
  Name f.name ∧ ∃ ty, token = f.name ++ ":" ++ ty ∧ Storage ty ∧ f.type = declared ty

theorem no_colon (valid : Name n) : ':' ∉ n.toList :=
  valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem split_typed (valid : Name n) (ty : String) :
    (n ++ ":" ++ ty).splitOn ":" = n :: ty.splitOn ":" := by
  apply (Text.splitOn_iff _ ':').mpr
  simpa using Text.Delimited.more (no_colon valid) ((Text.splitOn_iff ty ':').mp rfl)

private theorem common_type (h : ty = "word" ∨ ty = "vacant") : Storage ty := by
  refine ⟨.app ty [],.named (Types.atom ?_) ?_ .nil⟩ <;> rcases h with rfl | rfl <;>
    simp [Name,Grammar.Lexical.Name,Grammar.Lexical.Initial,Grammar.Lexical.Subsequent,Types.Regular]

private theorem typed_field (hit : annotation? s = some (raw,ty)) :
    parse s = .ok f ↔ Name raw ∧ Storage ty ∧ f = ⟨raw,declared ty⟩ := by
  by_cases plain : ty = "word" ∨ ty = "vacant"
  · have ok := common_type plain
    rcases plain with rfl | rfl <;>
      simp [parse,hit,identifier_iff,bind_iff,ok,declared,pure,Except.pure,and_assoc] <;>
      exact fun _ => eq_comm
  simp only [not_or] at plain
  simp [parse,plain.1,plain.2,hit,identifier_iff,bind_iff,Types.read_iff,Storage,declared,pure,Except.pure,and_assoc]
  exact fun _ _ _ => eq_comm

theorem parse_iff : parse token = .ok f ↔ Spells token f := by
  constructor
  · intro ok
    cases hit : annotation? token with
    | none => simp [parse,hit,throw] at ok
    | some pair =>
      obtain ⟨raw,ty⟩ := pair
      obtain ⟨valid,kind,rfl⟩ := (typed_field hit).mp ok
      have whole : token = raw ++ ":" ++ ty := String.ext (by simpa [List.append_assoc] using (spelling_some.mp hit).1)
      exact ⟨valid,ty,whole,kind,rfl⟩
  · rintro ⟨valid,ty,rfl,kind,decl⟩
    have hit : annotation? (f.name ++ ":" ++ ty) = some (f.name,ty) :=
      spelling_some.mpr ⟨by simp [List.append_assoc],no_colon valid⟩
    exact (typed_field hit).mpr ⟨valid,kind,by rw [←decl]⟩

end ViveProofs.CoreSyntax.Schemas
