-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split

/-! A named frame field is a physical identifier, optionally followed
    by a colon and one of the three storage kinds. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.SourceSlots (Field parse)
open Vive.System (Kind)
open Header (Name identifier_iff bind_iff)

def kind : Kind → String
  | .vacant => "vacant"
  | .word => "word"
  | .owner => "owner"

def Spells (token : String) (f : Field) :=
  Name f.name ∧ ((token = f.name ∧ f.kind = .vacant) ∨ token = f.name ++ ":" ++ kind f.kind)

private theorem exact_kind {err : String → String} {k : Kind} :
    (match tag with
     | "vacant" => Except.ok Kind.vacant | "word" => .ok .word | "owner" => .ok .owner
     | other => .error (err other)) = .ok k ↔ tag = kind k := by
  constructor
  · intro h
    split at h <;> cases h <;> rfl
  · rintro rfl; cases k <;> rfl

private theorem no_colon (valid : Name n) : ':' ∉ n.toList :=
  valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

private theorem attached (valid : Name n) : (n ++ ":" ++ kind k).splitOn ":" = [n,kind k] := by
  apply (Text.splitOn_two _ ':').mpr
  exact ⟨by simp,no_colon valid,by cases k <;> decide⟩

theorem parse_iff : parse token = .ok f ↔ Spells token f := by
  constructor
  · intro ok
    unfold parse at ok
    split at ok
    · rename_i n form
      obtain ⟨_,id_,done⟩ := bind_iff.mp ok
      obtain ⟨valid,rfl⟩ := identifier_iff.mp id_
      cases done
      refine ⟨valid,.inl ⟨?_,rfl⟩⟩
      exact ((Text.splitOn_one token ':').mp form).1
    · rename_i n tag form
      obtain ⟨_,id_,rest⟩ := bind_iff.mp ok
      obtain ⟨valid,rfl⟩ := identifier_iff.mp id_
      obtain ⟨k,tagged,done⟩ := bind_iff.mp rest
      have t : tag = kind k := exact_kind.mp tagged
      cases done
      apply And.intro valid
      right
      apply String.ext
      rw [←t]
      simpa using ((Text.splitOn_two token ':').mp form).1
    · cases ok
  · obtain ⟨name,k⟩ := f
    rintro ⟨valid,bare | typed⟩
    · change token = name ∧ k = .vacant at bare
      obtain ⟨eq,h⟩ := bare
      subst token; subst k
      have form : name.splitOn ":" = [name] := (Text.splitOn_one name ':').mpr ⟨rfl,no_colon valid⟩
      simp [parse,form,identifier_iff.mpr ⟨valid,rfl⟩,pure,Except.pure,bind,Except.bind]
    · change token = name ++ ":" ++ kind k at typed
      subst token
      unfold parse
      rw [attached valid]
      simp only [identifier_iff.mpr ⟨valid,rfl⟩,bind,Except.bind]
      cases k <;> rfl

theorem token (valid : Name (f : Field).name) : parse f.token = .ok f := by
  apply parse_iff.mpr
  obtain ⟨name,k⟩ := f
  refine ⟨valid,?_⟩
  cases k
  · exact .inl ⟨rfl,rfl⟩
  all_goals right; apply String.ext; simp [Field.token,kind]

end ViveProofs.CoreSyntax.Schemas

