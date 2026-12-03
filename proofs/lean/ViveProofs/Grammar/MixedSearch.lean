-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Angles.Paths
import ViveProofs.Grammar.Angles.Projection
import ViveProofs.Grammar.Search

/-! Search chooses a shift token or two type closers by context. A
derivation in the marked grammar also yields a derivation with the
same tree under the original closed grammar. -/
namespace ViveProofs.Grammar
open Vive.Surface (Token)

def searchMixed (g : Rules) (v : Vocabulary Token) (r : Rule) (raw : List Token) :
    Option (Tree × List Angles.Mark) :=
  searchPath (Angles.rules g) (Angles.vocabulary v) r (Angles.choices raw)

theorem searchMixed_sound (h : searchMixed g v r raw = some (tree,marks)) :
    Angles.Expansion raw marks ∧ check (Angles.rules g) (Angles.vocabulary v) r marks tree := by
  obtain ⟨p,c⟩ := searchPath_sound h
  exact ⟨(Angles.choices_iff _).mp p, c⟩

theorem searchMixed_valid (closed : Closed g) (h : searchMixed g v (.ref name) raw = some (tree,marks)) :
    (Angles.validate g v (.ref name) raw tree marks).isSome := by
  obtain ⟨expanded, marked⟩ := searchMixed_sound h
  exact Angles.validates expanded marked (Angles.project_ref closed marked)

theorem searchMixed_iff (closed : Closed g) :
    (searchMixed g v (.ref name) raw).isSome ↔ Angles.Derives g v (.ref name) raw := by
  constructor
  · intro h
    obtain ⟨⟨tree, marks⟩, ok⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨expanded, checked⟩ := searchMixed_sound ok
    exact ⟨marks, expanded, check_sound checked, check_sound (Angles.project_ref closed checked)⟩
  · rintro ⟨marks, expansion, d, _⟩
    exact searchPath_iff.mpr ⟨marks, (Angles.choices_iff _).mpr expansion, d⟩

end ViveProofs.Grammar
