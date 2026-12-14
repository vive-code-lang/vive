-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Origin
import ViveProofs.Text.Prefix

/-! References use a percentage marker, a frame name and an
    optional period followed by a state name. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (reference)
open Header (Name)

def suffix : Option String → List Char
  | none => []
  | some state => '.' :: state.toList

def Ref (token n : String) (state : Option String) := token.toList = '%' :: n.toList ++ suffix state

def Clear (n : String) := '.' ∉ n.toList

theorem clear_name (n : Name s) : Clear s :=
  n.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

variable {token : String}

theorem Ref.marker (r : Ref token n state) : token.startsWith "%" := (Text.startsWith_iff ..).mpr ⟨_,r⟩

theorem Ref.rest (r : Ref token n state) : (token.drop 1).data = n.toList ++ suffix state := by
  rw [Text.drop_eq,show token.data = '%' :: n.toList ++ suffix state from r]
  rfl

private theorem attached {token n : String} (prefix_ : token.startsWith "%") (rest : (token.drop 1).data = n.toList ++ suffix state) :
    Ref token n state := by
  obtain ⟨xs,eq⟩ := (Text.startsWith_iff ..).mp prefix_
  rw [Text.drop_eq,show token.data = '%' :: xs from eq] at rest
  change xs = _ at rest
  exact eq.trans (congrArg ('%' :: ·) rest)

theorem reference_iff {t : String} (prefix_ : t.startsWith "%") :
    reference t = .ok (n,state) ↔ Ref t n state ∧ Clear n ∧ ∀ s, state = some s → Clear s := by
  constructor
  · intro read
    unfold reference at read
    split at read
    · rename_i name eq
      cases read
      obtain ⟨same,clear⟩ := (Text.splitOn_one (t.drop 1) '.').mp eq
      exact ⟨attached prefix_ (by simp [suffix,same]),same ▸ clear,by simp⟩
    · rename_i name which eq
      cases read
      obtain ⟨rest,clear,sep⟩ := (Text.splitOn_two (t.drop 1) '.').mp eq
      exact ⟨attached prefix_ rest,clear,by simpa [Clear] using sep⟩
    · cases read
  · rintro ⟨ref,clean,known⟩
    unfold reference
    cases state with
    | none =>
      have plain : t.drop 1 = n := String.ext (by simpa [suffix] using ref.rest)
      have words : Vive.Source.splitFields (t.drop 1) '.' = [n] := (Text.splitOn_one _ '.').mpr ⟨plain,plain.symm ▸ clean⟩
      rw [words]
    | some s =>
      have words : Vive.Source.splitFields (t.drop 1) '.' = [n,s] := (Text.splitOn_two _ '.').mpr ⟨ref.rest,clean,known _ rfl⟩
      rw [words]

end ViveProofs.CoreSyntax.Schemas

