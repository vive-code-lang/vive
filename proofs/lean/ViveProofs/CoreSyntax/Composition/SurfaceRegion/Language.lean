-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Region
import ViveProofs.Grammar.Modules
import ViveProofs.CoreSyntax.StorageOp.Words

/-! The nested parser sees the captured brace and following body
    at the opening row's number. The frame form uses mixed tokens
    and angle alternatives. The value form uses the brace lexer. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Grammar (Rules Closed Profile Sentence recognize recognize_iff)
open scoped CoreSyntax.StorageOp

def rule (mixed : Bool) := if mixed then "frame-block" else "block"
def profile (mixed : Bool) : Profile := if mixed then .mixed else .value

def Language (sg : Rules) (path : String) (line : Nat) (mode : Bool) (code : String) :=
  Sentence sg (rule mode) path code (profile mode) line

def test (sg : Rules) (path : String) (line : Nat) (mode : Bool) (code : String) :=
  (recognize sg (rule mode) path code (profile mode) line).isOk

theorem test_iff (closed : Closed sg) : test sg path line mode code ↔ Language sg path line mode code :=
  recognize_iff closed _ _

def Valid (sg : Rules) (path : String) (x : Region) :=
  (∀ n ∈ x.dest.toList, Header.Name n) ∧ Language sg path x.first.number x.mixed x.code

def checked (closed : Closed sg) (path : String) (x : Region) : Decidable (Valid sg path x) := by
  letI : Decidable (Language sg path x.first.number x.mixed x.code) := decidable_of_iff _ (test_iff closed)
  unfold Valid; infer_instance

def Complete (sg : Rules) (path : String) (rs : List String) :=
  ∃ x, Located (printRows rs) x ∧ x.last.number = rs.length ∧ Valid sg path x

def complete (closed : Closed sg) (path : String) (rs : List String) : Decidable (Complete sg path rs) := by
  cases e : read path (printRows rs) with
  | none =>
    apply isFalse
    rintro ⟨_,h,_⟩
    rw [read_iff.mpr h] at e
    cases e
  | some x =>
    letI := checked closed path x
    refine decidable_of_iff (x.last.number = rs.length ∧ Valid sg path x) ?_
    exact ⟨fun h => ⟨x,read_iff.mp e,h⟩,fun ⟨_,h,v⟩ => Option.some.inj ((read_iff.mpr h).symm.trans e) ▸ v⟩

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
