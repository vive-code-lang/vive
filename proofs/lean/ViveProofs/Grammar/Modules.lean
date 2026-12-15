-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer
import ViveProofs.Grammar.Keywords
import ViveProofs.Grammar.Layout.Template
import ViveProofs.Grammar.MixedSearch
import Vive.Surface.Frame.Logical

/-! Complete source files include layout. Individual grammar productions can
    consume the same tokens directly, including grouped type closers. -/
namespace ViveProofs.Grammar
open Vive.Surface (Token)

inductive Profile where
  | mixed (names : Option (Array String) := none)
  | logical (names : Option (Array String) := none) (origins : Option (Array Vive.Surface.Frame.RowOrigin) := none)

/-- A captured private word has both a grammatical spelling and a
    private place key. Keep ordinary generated identifiers as written. -/
def capturedWords (origins : Option (Array Vive.Surface.Frame.RowOrigin)) (xs : List Token) :=
  match origins with
  | none => xs
  | some sites =>
    let tagged := Vive.Surface.Frame.Logical.privateTokens sites xs.toArray
    xs.zipWith (fun raw (t : Token) => if t.role matches .privateWord .. then t else raw) tagged.toList

theorem capturedWords_at {xs : List Token} {i : Nat} {t r : Token} (raw : xs[i]? = some r)
    (word : (Vive.Surface.Frame.Logical.privateTokens sites xs.toArray)[i]? = some t) :
    (capturedWords (some sites) xs)[i]? = some (if t.role matches .privateWord .. then t else r) := by
  simp [capturedWords,List.getElem?_zipWith,raw,word]

theorem capturedWords_length (origins) (xs : List Token) :
    (capturedWords origins xs).length = xs.length := by
  cases origins with
  | none => rfl
  | some sites =>
    simp only [capturedWords,List.length_zipWith,Vive.Surface.Frame.Logical.privateTokens]
    split <;> simp

def Profile.Derivation (profile : Profile) (g : Rules) (rule : Rule) (xs : List Token) : Prop :=
  match profile with
  | .mixed names => Angles.Derives g (Layout.Template.scope names xs Lexical.vocabulary) rule xs
  | .logical names origins =>
    ∃ ys, Layout.Valid (capturedWords origins xs) ys ∧ Angles.Derives g (Layout.Template.scope names ys) rule ys

/-- The entire stream, up to the final marker, derives from the chosen rule.
    A captured payload starts at its opening source line. -/
def Sentence (g : Rules) (rule path text : String) (profile := Profile.logical) (firstLine : Nat := 1) : Prop :=
  ∃ ts, Vive.Surface.lex path text firstLine = .ok ts ∧ ts.back?.map (·.text) = some "<eof>" ∧
    profile.Derivation g (.ref rule) ts.toList.dropLast

private def angles (g : Rules) (v : Vocabulary Token) (rule : Rule) (xs : List Token) :
    Option (PLift (Angles.Derives g v rule xs)) := do
  let (tree, marks) ← searchMixed g v rule xs
  Angles.validate g v rule xs tree marks

private def Profile.derive (g : Rules) (rule : Rule) (xs : List Token) :
    (profile : Profile) → Option (PLift (profile.Derivation g rule xs))
  | .mixed names => angles g (Layout.Template.scope names xs Lexical.vocabulary) rule xs
  | .logical names origins => do
    let placed ← (Layout.read (capturedWords origins xs)).toOption
    let valid ← angles g (Layout.Template.scope names placed.val) rule placed.val
    return ⟨placed.val, placed.property, valid.down⟩

private theorem angles_complete (closed : Closed g) (d : Angles.Derives g v (.ref name) xs) :
    (angles g v (.ref name) xs).isSome := by
  obtain ⟨⟨tree,marks⟩, found⟩ := Option.isSome_iff_exists.mp ((searchMixed_iff closed).mpr d)
  simpa [angles,found] using searchMixed_valid closed found

private theorem Profile.derive_complete (profile : Profile) (closed : Closed g)
    (d : profile.Derivation g (.ref name) xs) : (profile.derive g (.ref name) xs).isSome := by
  cases profile with
  | mixed names => exact angles_complete closed d
  | logical names origins =>
    obtain ⟨ys,valid,tree⟩ := d
    have h := Layout.read_iff.mpr valid
    cases placed : Layout.read (capturedWords origins xs) with
    | error e => simp [placed, Except.map] at h
    | ok y =>
      simp only [placed,Except.map,Except.ok.injEq] at h
      subst ys
      obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (angles_complete closed tree)
      simp [derive, placed, found, Except.toOption]

/-- Decide a named production over an already tokenized stream. -/
def Profile.derivation (profile : Profile) (closed : Closed g) (name : String) (xs : List Token) :
    Decidable (profile.Derivation g (.ref name) xs) :=
  match h : profile.derive g (.ref name) xs with
  | some d => .isTrue d.down
  | none => .isFalse (by
    intro d
    have found := profile.derive_complete closed d
    rw [h] at found
    cases found)

/-- Decide whether the source has a grammar derivation, including angle
    and layout constraints when relevant. -/
def recognize (g : Rules) (rule path text : String) (profile := Profile.logical) (firstLine : Nat := 1) :
    Except String (PLift (Sentence g rule path text profile firstLine)) := do
  match h : Vive.Surface.lex path text firstLine with
  | .error reason => throw reason
  | .ok ts =>
    if eof : ts.back?.map (·.text) = some "<eof>" then
      if let some d := profile.derive g (.ref rule) ts.toList.dropLast then
        return ⟨⟨ts, h, eof, d.down⟩⟩
      throw s!"{path}: no EBNF derivation found for '{rule}'"
    throw s!"{path}: missing final token"

/-- For a closed grammar, every successful tokenization ending in the
    required marker is recognized exactly when the chosen production has
    a derivation over that stream. -/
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
