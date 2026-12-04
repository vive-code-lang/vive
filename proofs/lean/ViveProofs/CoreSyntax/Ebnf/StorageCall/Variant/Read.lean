-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Sections
import ViveProofs.CoreSyntax.Header.Clauses
import ViveProofs.CoreSyntax.Types.Expression

/-! A variant branch takes its tag and payload before the first
    arrow and its sole destination after it. The physical arm
    groups are separated by standalone bars in source order. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Record Line Result)
open Vive.Core.Syntax.Variants (alternatives matchValue)
open Vive.Source (splitClause)
open Header (Split splitClause_iff)
open Physical.Nominal (Sections sections_iff)
open Types (Each each_iff)
namespace Variant

abbrev Arm := String × List String × String

def pattern (a : Arm) := a.1 :: a.2.1

def spell (a : Arm) := pattern a ++ ["->",a.2.2]

def Branch (ws : List String) (a : Arm) := Split "->" ws (pattern a) [a.2.2]

def parse (arm : List String) : Result Arm := do
  let (pattern,targets) ← splitClause "->" arm
  let tag :: payload := pattern | throw "expected a case name"
  let [label] := targets | throw "each variant case requires one continuation"
  return (tag,payload,label)

theorem parse_iff : parse ws = .ok a ↔ Branch ws a := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨pre,post⟩,split_,ok⟩ := Vive.Core.Result.bind_ok ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact splitClause_iff.mp split_
  · intro h
    rw [splitClause_iff.mpr h]
    rfl

def read (ws : List String) := (alternatives ws).mapM parse

def Arms (ws : List String) (as_ : List Arm) := ∃ groups, Sections ws groups ∧ Each Branch groups as_

theorem read_iff : read ws = .ok branches ↔ Arms ws branches := by
  rw [read,each_iff]
  simp only [parse_iff,Arms,←sections_iff,exists_eq_left']

private theorem exact_ (h : Each Branch groups arms) : arms.map spell = groups := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,ih]; exact congrArg (fun t => t :: _) a.1.symm

theorem Arms.sections (h : Arms ws as_) : Sections ws (as_.map spell) := by
  obtain ⟨_,sections_,ps⟩ := h
  rwa [exact_ ps]

theorem Arms.nonempty (h : Arms ws as_) : as_ ≠ [] := by
  intro empty
  have := h.sections.atLeastOne
  simp [empty] at this

theorem Arms.original (h : Arms ws as_) : ws = Sections.print (as_.map spell) := h.sections.original.symm

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
