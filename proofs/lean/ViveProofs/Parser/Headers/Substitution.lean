-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.InputGroups
import ViveProofs.Parser.Headers.Procedure
import ViveProofs.Parser.Headers.Arithmetic
import ViveProofs.Parser.Declarations.Module

/-! Named signatures replace the reference and its colon. Qualification
    changes only the declared name spelling and preserves both its
    location and the last token of the array. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical (Signatures groupTokens? namedPrefix expandNamed qualify substitute nameIndex argumentStart)
open Direct (word word_test)
open Declarations (except_bind_ok)

def Replaced (table : Signatures) (defaults : Vive.Surface.Frame.PlaceTypes) (tokens : Array Token) (i : Nat) (out : Array Token) :=
  if word tokens i = some ":" then
    ∃ sig, (groupTokens? table defaults tokens[i+1]! = some sig ∧ word tokens (i+2) ≠ some "=>") ∧
      ¬(word tokens (nameIndex tokens+1) = some "<" ∧ word sig 0 = some "<") ∧
      out = namedPrefix tokens i sig ++ tokens.extract (i+2) tokens.size
  else out = tokens

theorem replaced_iff : expandNamed path table defaults tokens i = .ok out ↔ Replaced table defaults tokens i out := by
  unfold expandNamed Replaced
  simp only [Bool.and_eq_true,word_test]
  by_cases mark : word tokens i = some ":"
  · cases eq : groupTokens? table defaults tokens[i+1]! <;> by_cases arrow : word tokens (i+2) = some "=>" <;>
      simp [mark,eq,arrow,pure,Except.pure,bind,Except.bind,Vive.Surface.failAt]
    split
    · rename_i both
      simp [both.1,both.2]
    · simp_all [eq_comm]
  · simp [mark,pure,Except.pure,eq_comm]

def qualifyAt (tokens : Array Token) (index : Nat) (qualifier : String) (j : Nat) :=
  if !qualifier.isEmpty && index+1 < tokens.size && index == j then
    tokens[j]?.map (fun n => {n with text := qualifier ++ n.text})
  else tokens[j]?

theorem qualify_at : (qualify tokens i q)[j]? = qualifyAt tokens i q j := by
  unfold qualify qualifyAt
  by_cases eq : i = j
  · subst j
    by_cases yes : (!q.isEmpty && i+1 < tokens.size) = true <;> simp [yes,Array.getElem?_modify]
  · by_cases yes : (!q.isEmpty && i+1 < tokens.size) = true <;> simp [yes,eq,Array.getElem?_modify]

theorem qualify_size : (qualify tokens i q).size = tokens.size := by unfold qualify; split <;> simp

theorem qualify_site {j : Nat} : ((qualify tokens i q)[j]?).map (·.toSite) = (tokens[j]?).map (·.toSite) := by
  rw [qualify_at]
  unfold qualifyAt
  split
  · cases tokens[j]? <;> rfl
  · rfl

theorem qualify_last : (qualify tokens i q).back? = tokens.back? := by
  simp only [Array.back?_eq_getElem?,qualify_size,qualify_at]
  unfold qualifyAt
  split
  · rename_i active
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at active
    omega
  · rfl

def Qualified (ts : Array Token) (i : Nat) (q : String) (out : Array Token) :=
  ∀ j : Nat, out[j]? = qualifyAt ts i q j

theorem qualified_iff : qualify ts i q = out ↔ Qualified ts i q out := by
  constructor
  · rintro rfl j; exact qualify_at
  · intro h
    apply Array.ext_getElem?
    intro j
    exact qualify_at.trans (h j).symm

def Substituted (ts : Array Token) (table : Signatures) (defaults : Vive.Surface.Frame.PlaceTypes) (q : String) (out : Array Token) :=
  ∃ raw, Replaced table defaults ts (argumentStart ts) raw ∧ ∃ expanded, Grouped table defaults raw expanded ∧ Qualified expanded (nameIndex ts) q out

theorem substituted_iff : substitute path ts table defaults q = .ok out ↔ Substituted ts table defaults q out := by
  simp only [substitute,except_bind_ok,pure,Except.pure,Except.ok.injEq,replaced_iff,grouped_iff,qualified_iff,Substituted]

end ViveProofs.Parser.Headers
