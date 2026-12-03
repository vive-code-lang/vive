-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Profiles
import ViveProofs.Grammar.MixedParser

/-! Connect the parser's choice of input to the complete scalar judgment.
    Its value path first tries ordinary lexing. A physical procedure or
    enabled typed declaration authorizes a fallback to mixed lexing. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface
open Vive.Core (Result)

/-- The input accepted by the value reader, including its fallback.
    The mixed-profile stream agrees exactly with an ordinary success. -/
def ParserInput (path text : String) (places : Bool) (ts : Array Token) :=
  Scan true path (.atPosition 1 1) text.toList (.ok ts.toList) ∧
    (Scan false path (.atPosition 1 1) text.toList (.ok ts.toList) ∨
      ts.any (·.text == "proc") ∨ places = true ∧ Frame.typedHeads ts)

private def route (path text : String) (places : Bool) : Result (Array Token) :=
  match lex path text 1 with
  | .ok ts => .ok ts
  | .error e => do
    let ts ← lexMixed path text 1
    unless ts.any (·.text == "proc") || (places && Frame.typedHeads ts) do throw e
    return ts

private theorem route_iff : route path text places = .ok ts ↔ ParserInput path text places ts := by
  unfold route ParserInput
  rw [←lexMixed_ok_iff, ←lex_ok_iff]
  cases v : lex path text 1 with
  | ok ordinary => simp [lexMixed_of_lex v]; exact Or.inl
  | error e =>
    cases m : lexMixed path text 1 with
    | error _ => simp [bind, Except.bind]
    | ok mixed =>
      simp only [bind, Except.bind, pure, Except.pure, Bool.or_eq_true, Bool.and_eq_true]
      split <;> simp_all <;> rintro rfl <;> assumption

private theorem bind_iff (r : Result α) (f : α → Result β) :
    (r >>= f) = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [bind, Except.bind]

/-- Every successful module parse uses a token stream justified by the
    scalar scanner. The remaining parser depends on just that array. -/
theorem value_parser_iff (path : String) (role : ModuleRole) :
    ∃ parse : Array Token → Result ParsedModule, ∀ text output,
      parseModule path text role = .ok output ↔
        ∃ ts, ParserInput path text false ts ∧ parse ts = .ok output := by
  have factor : ∃ parse : Array Token → Result ParsedModule, ∀ text,
      parseModule path text role = (route path text false >>= parse) := by
    refine ⟨?_, ?_⟩
    rotate_left
    intro text
    unfold parseModule
    exact rfl
  obtain ⟨parse, reader⟩ := factor
  refine ⟨parse, ?_⟩
  intro text output
  simp only [reader, bind_iff, route_iff]

/-- The explicit-frame bit selects the parser for a source whose
    mixed token stream has the given scalar derivation. -/
theorem parts_iff (path : String) (file : Option String) (role : ModuleRole) :
    ∃ parse : Bool → Array Token → Result ModuleParts, ∀ text output,
      readModuleParts path text file role = .ok output ↔
        ∃ ts, Scan true path (.atPosition 1 1) text.toList (.ok ts.toList) ∧
          parse (Frame.explicitModule text) ts = .ok output := by
  obtain ⟨parse, reader⟩ := Grammar.parts_use_tokens path file role
  refine ⟨parse, ?_⟩
  intro text output
  simp only [reader, bind_iff, lexMixed_ok_iff]

end ViveProofs.Grammar.Lexer
