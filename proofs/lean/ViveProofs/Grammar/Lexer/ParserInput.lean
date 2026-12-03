-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Profiles
import ViveProofs.Grammar.Lexer.Heads
import ViveProofs.Grammar.MixedParser

/-! Connect the parser's choice of input to the complete scalar judgment.
    Its value path first tries ordinary lexing. A physical procedure or
    enabled typed declaration authorizes a fallback to mixed lexing. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface
open Vive.Core (Result)
open Vive.Surface.Parser (valueTokens)

/-- A strict success supplies the ordinary stream. The fallback records
    both the strict rejection and its separately scanned mixed stream. -/
def ParserInput (path text : String) (places : Bool) (ts : Array Token) :=
  Scan false path (.atPosition 1 1) text.toList (.ok ts.toList) ∨
    (∃ e, Scan false path (.atPosition 1 1) text.toList (.error e)) ∧
      Scan true path (.atPosition 1 1) text.toList (.ok ts.toList) ∧ Fallback ts places

theorem valueTokens_iff : valueTokens path text places = .ok ts ↔ ParserInput path text places ts := by
  unfold valueTokens ParserInput
  simp only [←lexMixed_ok_iff, ←lex_ok_iff, ←lex_error_iff, ←hasPlaceHead_iff]
  cases v : lex path text 1 with
  | ok ordinary => simp [pure,Except.pure]
  | error e =>
    cases m : lexMixed path text 1 with
    | error _ => simp [bind, Except.bind]
    | ok mixed =>
      simp only [bind, Except.bind, pure, Except.pure]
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
      parseModule path text role = (valueTokens path text false >>= parse) := by
    refine ⟨?_, ?_⟩
    rotate_left
    intro text
    unfold parseModule
    exact rfl
  obtain ⟨parse, reader⟩ := factor
  refine ⟨parse, ?_⟩
  intro text output
  simp only [reader, bind_iff, valueTokens_iff]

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
