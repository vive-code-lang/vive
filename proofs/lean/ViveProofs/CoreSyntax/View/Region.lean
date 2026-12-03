-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Argument
import ViveProofs.CoreSyntax.Header.Clauses

/-! The lexical extent of a view loan measured in its parent's cells.
    The initial allocation identity in the view program is zero. -/
namespace ViveProofs.CoreSyntax.View
open Vive.Memory
open Text
open Vive.Frontend.ViewSyntax

def access : Vive.Memory.Mode → String
  | .read => "read"
  | .write => "write"

inductive Region : List String → Loan → Prop where
  | known (start : Natural raw lo) (count : Natural size len) :
      Region [access mode,raw,size] ⟨⟨0,lo,len⟩,mode⟩

theorem literal_iff : natLiteral token = .ok n ↔ Natural token n := by
  rw [← toNat_iff,natLiteral]
  cases token.toNat? <;> simp

theorem symbol_iff : symbol wanted words = .ok rest ↔ words = wanted :: rest := by
  cases words with
  | nil => simp [symbol]
  | cons head tail => by_cases same : head = wanted <;> simp [symbol,same]

theorem region_iff : loan tokens = .ok (region,rest) ↔
    ∃ before, tokens = "(" :: (before ++ rest) ∧ Region before region := by
  constructor
  · intro read
    unfold loan at read
    split at read
    · split at read <;> simp [Header.bind_iff,literal_iff,pure,Except.pure,throw] at read
      all_goals
        obtain ⟨_,a,_,b,rfl,rfl⟩ := read
        exact ⟨_,rfl,.known a b⟩
    · contradiction
  · rintro ⟨before,rfl,h⟩
    cases h with
    | known lo len =>
      rename_i mode
      cases mode <;> simp [loan,access,literal_iff.mpr lo,literal_iff.mpr len,pure,Except.pure,bind,Except.bind]

theorem Region.read (h : Region words view) : loan ("(" :: (words ++ rest)) = .ok (view,rest) :=
  region_iff.mpr ⟨words,rfl,h⟩

end ViveProofs.CoreSyntax.View
