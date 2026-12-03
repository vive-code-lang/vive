-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Extension

/-! The sum vocabulary preserves Surface tokens and has a separate
    lexical class for certified physical parts. Every original
    derivation embeds, including recursive references. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rule Rules Derives Vocabulary)

def sum (v : Vocabulary α) (ready : β → Bool) : Vocabulary (Sum α β) where
  literal
    | text, .inl original => v.literal text original
    | _, .inr _ => false
  token
    | kind, .inl original => v.token kind original
    | kind, .inr physical => kind == cls && ready physical

theorem embed (d : Derives g v r xs) (ready : β → Bool) :
    Derives (syntaxOf g) (sum v ready) r (xs.map Sum.inl) := by
  induction d with
  | literal h => exact .literal h
  | token h => exact .token h
  | @ref n _ _ found _ ih =>
    by_cases e : n = entry
    · subst n; exact .ref (extended found) (.left ih)
    · exact .ref (unchanged e found) ih
  | seq _ _ l r => rw [List.map_append]; exact .seq l r
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | absent => exact .absent
  | present _ ih => exact .present ih
  | nil => exact .nil
  | more _ _ l r => rw [List.map_append]; exact .more l r

theorem introduce (has : (g.lookup entry).isSome) (ok : ready p = true) :
    Derives (syntaxOf g) (sum v ready) (.ref entry) [.inr p] := by
  obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp has
  apply Derives.ref (extended found)
  exact .right (.token (by simp [sum,ok]))

end ViveProofs.CoreSyntax.Composition
