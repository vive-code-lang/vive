-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.MixedParser
import ViveProofs.Grammar.Keywords
import ViveProofs.Grammar.Layout
import ViveProofs.Grammar.MixedSearch

/-! Surface token streams of value, physical frame and indented logical forms.
    The named production is interpreted over the original lexer tokens with
    the layout and type-closing conventions of the selected profile. -/

namespace ViveProofs.Grammar
open Vive.Surface (Token ParsedModule lex parseModule)

/-- For a successful value lexer the production parser consumes its exact
    token array. This also covers token arrays on which parsing fails. -/
theorem parser_uses_tokens (path : String) :
    ∃ parse : Array Token → Except String ParsedModule, ∀ text ts,
    lex path text 1 = .ok ts → parseModule path text = parse ts := by
  refine ⟨?_, ?_⟩
  rotate_left
  intro text ts h
  unfold parseModule
  change ((match lex path text 1 with | .ok t => pure t | .error e => _) >>= _) = _
  rw [h]
  simp only [pure_bind]
  exact rfl

inductive Profile where
  | value
  | mixed
  | logical

/-- Follow the same header classification as the production source reader.
    In the last case, only the logical forms of the physical sources have
    productions in Surface S0. -/
def Profile.ofText (text : String) : Profile :=
  if Vive.Surface.Frame.isModule text then .mixed
  else if Vive.Source.isSurface text then .value
  else .logical

def Profile.lex (profile : Profile) (path text : String) : Except String (Array Token) :=
  match profile with
  | .value => Vive.Surface.lex path text 1
  | .mixed | .logical => Vive.Surface.lexMixed path text 1

def Profile.Derivation (profile : Profile) (g : Rules) (rule : Rule) (xs : List Token) : Prop :=
  match profile with
  | .value => Derives g Lexical.vocabulary rule xs
  | .mixed => Angles.Derives g Lexical.vocabulary rule xs
  | .logical => ∃ ys, Layout.Valid xs ys ∧ Angles.Derives g Layout.vocabulary rule ys

/-- The entire lexer output, up to the final marker, has a derivation. -/
def Sentence (g : Rules) (rule path text : String) (profile := Profile.ofText text) : Prop :=
  ∃ ts, profile.lex path text = .ok ts ∧ ts.back?.map (·.text) = some "<eof>" ∧
    profile.Derivation g (.ref rule) ts.toList.dropLast

/-- The relation includes exactly the token streams with a finite tree that
    the checker consumes in full. -/
theorem sentence_iff (h : lex path text 1 = .ok ts) (eof : ts.back?.map (·.text) = some "<eof>") :
    Sentence g rule path text .value ↔
      ∃ tree, check g Lexical.vocabulary (.ref rule) ts.toList.dropLast tree := by
  constructor
  · rintro ⟨_, same, _, d⟩
    cases Except.ok.inj (same.symm.trans h)
    exact derives_iff.mp d
  · intro valid
    exact ⟨ts, h, eof, derives_iff.mpr valid⟩

private def angles (g : Rules) (v : Vocabulary Token) (rule : Rule) (xs : List Token) :
    Option (PLift (Angles.Derives g v rule xs)) := do
  let (tree, marks) ← searchMixed g v rule xs
  Angles.validate g v rule xs tree marks

private def Profile.derive (g : Rules) (rule : Rule) (xs : List Token) :
    (profile : Profile) → Option (PLift (profile.Derivation g rule xs))
  | .value => do
    let tree ← search g Lexical.vocabulary rule xs
    if valid : check g Lexical.vocabulary rule xs tree then return ⟨check_sound valid⟩
    none
  | .mixed => angles g Lexical.vocabulary rule xs
  | .logical => do
    let placed ← (Layout.read xs).toOption
    let valid ← angles g Layout.vocabulary rule placed.val
    return ⟨placed.val, placed.property, valid.down⟩

/-- Search proposes a witness. The independent checker establishes the
    derivation, including angle and layout constraints when relevant. -/
def recognize (g : Rules) (rule path text : String) (profile := Profile.ofText text) :
    Except String (PLift (Sentence g rule path text profile)) := do
  match h : profile.lex path text with
  | .error reason => throw reason
  | .ok ts =>
    if eof : ts.back?.map (·.text) = some "<eof>" then
      if let some d := profile.derive g (.ref rule) ts.toList.dropLast then
        return ⟨⟨ts, h, eof, d.down⟩⟩
      throw s!"{path}: no EBNF derivation found for '{rule}'"
    throw s!"{path}: missing final token"

end ViveProofs.Grammar
