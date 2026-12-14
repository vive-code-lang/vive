-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Pattern
import ViveProofs.Text.Join

/-! Field names and type annotations use the ordinary lexical rules. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.SourceSlots (Field parse)
open Header (Name identifier_iff bind_iff)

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

private theorem parsed (raw : String) (rest : List String) (parts : token.splitOn ":" = raw :: rest) :
    parse token = .ok f ↔ Name raw ∧ f.name = raw ∧
      (if rest = [] then f.type = none else
        Storage (":".intercalate rest) ∧ f.type = declared (":".intercalate rest)) := by
  change Vive.Source.splitFields token ':' = _ at parts
  simp only [parse,parts,bind_iff,identifier_iff]
  cases f with
  | mk name ty =>
    cases rest with
    | nil => simp [pure,Except.pure,eq_comm,and_assoc,exists_and_left]
    | cons a l =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,List.cons_ne_nil,bind_iff,pure,
        Except.pure,Except.ok.injEq,Field.mk.injEq,beq_iff_eq,declared,exists_const,true_and,Types.read_iff]
      exact ⟨fun ⟨_,⟨ok,rfl⟩,t,valid,x,y⟩ => ⟨ok,x.symm,⟨t,valid⟩,y.symm⟩,
        fun ⟨ok,x,⟨t,valid⟩,y⟩ => ⟨raw,⟨ok,rfl⟩,t,valid,x.symm,y.symm⟩⟩

theorem parse_iff : parse token = .ok f ↔ Spells token f := by
  constructor
  · intro ok
    cases h : token.splitOn ":" with
    | nil => exact (((Text.splitOn_iff _ ':').mp h).nonempty rfl).elim
    | cons n tail =>
      obtain ⟨valid,rfl,decl⟩ := (parsed _ _ h).mp ok
      refine ⟨valid,?_⟩
      cases tail with
      | nil => exact .inl ⟨((Text.splitOn_one token ':').mp h).1,decl⟩
      | cons a rest =>
        refine .inr ⟨":".intercalate (a :: rest),?_,decl⟩
        have s := (Text.Pattern.joined token ":").symm
        rwa [h,Text.intercalate_cons _ _ _ (List.cons_ne_nil a rest)] at s
  · rintro ⟨valid,⟨rfl,v⟩ | ⟨ty,rfl,ok,v⟩⟩
    · exact (parsed _ [] ((Text.splitOn_one _ ':').mpr ⟨rfl,no_colon valid⟩)).mpr ⟨valid,rfl,v⟩
    · apply (parsed _ _ (split_typed valid ty)).mpr
      have full : ty.splitOn ":" ≠ [] := ((Text.splitOn_iff ty ':').mp rfl).nonempty
      rw [if_neg full,Text.Pattern.joined]
      exact ⟨valid,rfl,ok,v⟩

end ViveProofs.CoreSyntax.Schemas
