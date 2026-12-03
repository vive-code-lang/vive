-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexical

/-! Check the reserved-word production in the grammar being read. Its
    alternatives can be regrouped or reordered without changing which
    token spellings are reserved by the value parser. -/

namespace ViveProofs.Grammar
open Vive.Surface (Token reserved)
open Lexical (vocabulary keywords)

private def alternatives : Rule → Option (List String)
  | .literal w => some [w]
  | .alt l r => do return (← alternatives l) ++ (← alternatives r)
  | _ => none

/-- The declared alternatives and the parser's hard words have the same
    membership. A missing rule or a non-literal alternative fails. -/
def DeclaredKeywords (g : Rules) : Prop :=
  ((g.lookup "reserved-word").bind alternatives).any fun ws =>
    decide (ws ⊆ keywords ∧ keywords ⊆ ws)

instance (g : Rules) : Decidable (DeclaredKeywords g) := by
  unfold DeclaredKeywords
  infer_instance

private theorem alternatives_iff (r : Rule) (words : alternatives r = some ws) :
    Derives g vocabulary r xs ↔ ∃ t : Token, xs = [t] ∧ t.text ∈ ws := by
  induction r generalizing ws with
  | literal w =>
    cases Option.some.inj words
    constructor
    · intro d
      cases d with
      | literal h => exact ⟨_, rfl, List.mem_singleton.mpr (beq_iff_eq.mp h)⟩
    · rintro ⟨t, rfl, h⟩
      exact .literal (beq_iff_eq.mpr (List.mem_singleton.mp h))
  | alt a b la lb =>
    cases left : alternatives a <;> cases right : alternatives b <;>
      simp [alternatives, left, right] at words
    subst ws
    constructor
    · intro d
      cases d with
      | left e =>
        obtain ⟨t, same, h⟩ := (la left).mp e
        exact ⟨t, same, List.mem_append_left _ h⟩
      | right e =>
        obtain ⟨t, same, h⟩ := (lb right).mp e
        exact ⟨t, same, List.mem_append_right _ h⟩
    · rintro ⟨t, same, h⟩
      cases List.mem_append.mp h with
      | inl h => exact .left ((la left).mpr ⟨t, same, h⟩)
      | inr h => exact .right ((lb right).mpr ⟨t, same, h⟩)
  | token _ | ref _ | seq _ _ | optional _ | many _ => contradiction

/-- The production derives exactly a single token whose spelling is
    reserved by the production parser. -/
theorem DeclaredKeywords.derives (valid : DeclaredKeywords g) :
    Derives g vocabulary (.ref "reserved-word") xs ↔ ∃ t : Token, xs = [t] ∧ reserved t.text := by
  cases rule : g.lookup "reserved-word" with
  | none => simp [DeclaredKeywords, rule] at valid
  | some r =>
    cases words : alternatives r with
    | none => simp [DeclaredKeywords, rule, words] at valid
    | some ws =>
      simp only [DeclaredKeywords, rule, Option.bind, words, Option.any_some, decide_eq_true_eq] at valid
      constructor
      · intro d
        cases d with
        | ref h e =>
          cases Option.some.inj (h.symm.trans rule)
          obtain ⟨t, same, ins⟩ := (alternatives_iff _ words).mp e
          exact ⟨t, same, by rw [Lexical.reserved_eq]; exact List.contains_iff_mem.mpr (valid.1 ins)⟩
      · rintro ⟨t, same, h⟩
        rw [Lexical.reserved_eq, List.contains_iff_mem] at h
        exact .ref rule ((alternatives_iff _ words).mpr ⟨t, same, valid.2 h⟩)

theorem DeclaredKeywords.reserved_iff (valid : DeclaredKeywords g) (t : Token) :
    Derives g vocabulary (.ref "reserved-word") [t] ↔ reserved t.text := by
  simp [valid.derives]

/-- With the checked grammar, the production parser accepts a fresh
    identifier exactly when it has the ASCII name shape and the grammar
    has no reserved-word derivation for it. A known place in the cursor
    can also be named. Both cases advance by one token. -/
theorem DeclaredKeywords.identifier_iff (valid : DeclaredKeywords g) (c : Vive.Surface.Cursor)
    (site : c.tokens[c.pos]? = some t) :
    Vive.Surface.identifier.finish c = .ok (u, next) ↔
      ((Lexical.Name t.text ∧ ¬Derives g vocabulary (.ref "reserved-word") [t]) ∨ c.hasPlace t.text) ∧
        t = u ∧ {c with pos := c.pos + 1} = next := by
  rw [Lexical.identifier_iff c site, Lexical.ident_iff, valid.reserved_iff, Lexical.reserved_eq,
    List.contains_iff_mem]

end ViveProofs.Grammar
