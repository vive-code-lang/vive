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

def Profile.lex (profile : Profile) (path text : String) (firstLine : Nat := 1) : Except String (Array Token) :=
  match profile with
  | .value => Vive.Surface.lex path text firstLine
  | .mixed | .logical => Vive.Surface.lexMixed path text firstLine

def Profile.Derivation (profile : Profile) (g : Rules) (rule : Rule) (xs : List Token) : Prop :=
  match profile with
  | .value => Derives g Lexical.vocabulary rule xs
  | .mixed => Angles.Derives g Lexical.vocabulary rule xs
  | .logical => ∃ ys, Layout.Valid xs ys ∧ Angles.Derives g Layout.vocabulary rule ys

/-- The entire stream, up to the final marker, derives from the chosen rule.
    A captured payload starts at its opening source line. -/
def Sentence (g : Rules) (rule path text : String) (profile := Profile.ofText text) (firstLine : Nat := 1) : Prop :=
  ∃ ts, profile.lex path text firstLine = .ok ts ∧ ts.back?.map (·.text) = some "<eof>" ∧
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
  | .value =>
    if d : Derives g Lexical.vocabulary rule xs then some ⟨d⟩ else none
  | .mixed => angles g Lexical.vocabulary rule xs
  | .logical => do
    let placed ← (Layout.read xs).toOption
    let valid ← angles g Layout.vocabulary rule placed.val
    return ⟨placed.val, placed.property, valid.down⟩

private theorem angles_complete (closed : Closed g) (d : Angles.Derives g v (.ref name) xs) :
    (angles g v (.ref name) xs).isSome := by
  obtain ⟨⟨tree,marks⟩, found⟩ := Option.isSome_iff_exists.mp ((searchMixed_iff closed).mpr d)
  simpa [angles,found] using searchMixed_valid closed found

private theorem Profile.derive_complete (profile : Profile) (closed : Closed g)
    (d : profile.Derivation g (.ref name) xs) : (profile.derive g (.ref name) xs).isSome := by
  cases profile with
  | value => simp [derive, Derivation] at *; exact d
  | mixed => exact angles_complete closed d
  | logical =>
    obtain ⟨ys,valid,tree⟩ := d
    have h := Layout.read_iff.mpr valid
    cases placed : Layout.read xs with
    | error e => simp [placed, Except.map] at h
    | ok y =>
      simp only [placed,Except.map,Except.ok.injEq] at h
      subst ys
      obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (angles_complete closed tree)
      simp [derive, placed, found, Except.toOption]

/-- Decide whether the source has a grammar derivation, including angle
    and layout constraints when relevant. -/
def recognize (g : Rules) (rule path text : String) (profile := Profile.ofText text) (firstLine : Nat := 1) :
    Except String (PLift (Sentence g rule path text profile firstLine)) := do
  match h : profile.lex path text firstLine with
  | .error reason => throw reason
  | .ok ts =>
    if eof : ts.back?.map (·.text) = some "<eof>" then
      if let some d := profile.derive g (.ref rule) ts.toList.dropLast then
        return ⟨⟨ts, h, eof, d.down⟩⟩
      throw s!"{path}: no EBNF derivation found for '{rule}'"
    throw s!"{path}: missing final token"

/-- For a closed grammar, every successful tokenization ending in the
    required marker is recognized exactly when the chosen production has
    a derivation over that stream. This covers all three profiles. -/
theorem recognize_iff (closed : Closed g) (profile : Profile) (firstLine : Nat := 1) :
    (recognize g rule path text profile firstLine).isOk ↔ Sentence g rule path text profile firstLine := by
  constructor
  · intro ok
    cases result : recognize g rule path text profile firstLine with
    | ok p => exact p.down
    | error reason => rw [result] at ok; contradiction
  · rintro ⟨ts,lexed,eof,d⟩
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (profile.derive_complete closed d)
    unfold recognize
    split <;> rename_i h
    · simp [lexed] at h
    · cases Except.ok.inj (h.symm.trans lexed)
      simp [eof,found]; rfl

end ViveProofs.Grammar
