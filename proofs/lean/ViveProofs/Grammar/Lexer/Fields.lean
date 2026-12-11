-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Heads

/-! Disambiguating an ordinary scalar record from a record with a
    Core field. The evidence must precede the first closing brace. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (hasCoreField)
open Vive.Core (reservedTypeName)

def spelling (ts : Array Token) (i : Nat) := (ts[i]?.map (·.text)).getD ""

theorem spelling_at {ts : Array Token} (h : i < ts.size) : spelling ts i = ts[i].text := by simp [spelling,h]

theorem spelling_bang (ts : Array Token) (i : Nat) : spelling ts i = ts[i]!.text := by
  by_cases h : i < ts.size
  · simp [spelling,h,getElem!_pos ts i h]
  · rw [getElem!_neg ts i h]
    unfold spelling
    rw [getElem?_neg ts i h]
    rfl

def CoreType (name : String) := (∃ ty, Vive.Core.TypeExpr.builtinAtom name = some ty) ∨
  name ∈ ["view","mutview","array","range","destinations","destination","cell","buffer","slots","compact","ref","slice","mutslice"]

theorem reserved_iff (name : String) : reservedTypeName name ↔ CoreType name := by
  simp only [reservedTypeName,CoreType,Bool.or_eq_true,Option.isSome_iff_exists,List.contains_iff_mem]

def Specific (ts : Array Token) (i : Nat) (field : String → Prop) :=
  spelling ts i = "<" ∨ spelling ts (i-1) = ":" ∧ field (spelling ts i)

def Fields (ts : Array Token) (i : Nat) (field : String → Prop) :=
  ∃ j, i ≤ j ∧ j < ts.size ∧ Specific ts j field ∧ ∀ k, i ≤ k → k ≤ j → spelling ts k ≠ "}"

private theorem step (ts : Array Token) (i : Nat) (field : String → Prop) :
    Fields ts i field ↔ i < ts.size ∧ spelling ts i ≠ "}" ∧ (Specific ts i field ∨ Fields ts (i+1) field) := by
  constructor
  · rintro ⟨j,after,inside,hit,clear⟩
    refine ⟨by omega,clear i (by omega) after,?_⟩
    by_cases same : i = j
    · exact .inl (same ▸ hit)
    · exact .inr ⟨_,by omega,inside,hit,fun k h => clear k (by omega)⟩
  · rintro ⟨inside,open_,hit | ⟨j,after,lt,hit,clear⟩⟩
    · exact ⟨i,by omega,inside,hit,fun k lo hi => (show k = i by omega) ▸ open_⟩
    · refine ⟨j,by omega,lt,hit,fun k lo hi => ?_⟩
      by_cases same : k = i
      · exact same ▸ open_
      · exact clear _ (by omega) hi

theorem fields_iff (ts : Array Token) (i : Nat) {check : String → Bool} {field : String → Prop}
    (ok : ∀ n, check n ↔ field n) : hasCoreField ts i check ↔ Fields ts i field := by
  rw [hasCoreField,step]
  split
  · rename_i inside
    simp only [inside,true_and,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Specific,
      ←spelling_at inside,←spelling_bang ts (i-1),ok,fields_iff ts (i+1) ok]
  · simp [*]
termination_by ts.size - i

end ViveProofs.Grammar.Lexer
