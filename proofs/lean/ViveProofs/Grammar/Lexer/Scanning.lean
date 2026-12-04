-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Transition

/-! The production value and mixed profiles implement the scalar `Scan`
    relation exactly on every source string. These theorems include every
    returned spelling and coordinate and the exact error on rejection. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site Token lex lexMixed failAt)
open Vive.Surface.Lexer (scanTokens)

private theorem scanned {s path : String} (h : Suffix s pos cs) (out : Array Token) (line col : Nat) :
    ∃ result, Scan mode path (.atPosition line col) cs result ∧
      (scanTokens s path mode pos line col out).map Array.toList = result.map (out.toList ++ ·) := by
  cases cs with
  | nil =>
    refine ⟨_, .eof, ?_⟩
    rw [scan_tokens, dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _), Array.push_eq_append_singleton]
    simp [Except.map]
  | cons c cs =>
    let site := Site.atPosition line col
    let kind := select mode c cs
    rcases transition (path := path) (mode := mode) (line := line) (col := col) (out := out) h with
      ⟨missing, rejected⟩ | ⟨piece, rest, best, live, next⟩
    · exact ⟨_, .reject missing, by rw [rejected]; rfl⟩
    · have rem := Suffix.advance (best.split ▸ h)
      let end_ := advance site piece
      let saved := out ++ (kind.keep site piece).toArray
      obtain ⟨result, trace, agreement⟩ := scanned (mode := mode) (path := path) rem saved end_.line end_.column
      rw [advance_origin] at trace
      refine ⟨_, .consume best live trace, ?_⟩
      rw [next, resume, agreement]
      cases result <;> simp [Except.map, saved, kind, site, List.append_assoc]
termination_by cs.length
decreasing_by
  have eq := congrArg List.length best.split
  simp only [List.length_append] at eq
  have n : 0 < piece.length := by cases piece <;> first | contradiction | simp
  subst_vars
  omega

/-- The result at the start of any suffix, with an initially empty output. -/
theorem scan_iff {s path : String} (h : Suffix s pos cs) :
    (scanTokens s path mode pos line col #[]).map Array.toList = result ↔
      Scan mode path (.atPosition line col) cs result := by
  obtain ⟨actual, run, same⟩ := scanned (mode := mode) (path := path) h #[] line col
  have eq : (scanTokens s path mode pos line col #[]).map Array.toList = actual := by
    rw [same]
    cases actual <;> rfl
  rw [eq]
  exact ⟨fun e => e ▸ run, run.unique⟩

theorem lex_iff :
    (lex path source line).map Array.toList = result ↔ Scan false path (.atPosition line 1) source.toList result :=
  scan_iff (Suffix.start source)

theorem lexMixed_iff :
    (lexMixed path source line).map Array.toList = result ↔ Scan true path (.atPosition line 1) source.toList result :=
  scan_iff (Suffix.start source)

theorem lex_ok_iff :
    lex path source line = .ok tokens ↔ Scan false path (.atPosition line 1) source.toList (.ok tokens.toList) := by
  rw [←lex_iff]
  cases lex path source line <;> simp [Except.map]

theorem lexMixed_ok_iff :
    lexMixed path source line = .ok tokens ↔ Scan true path (.atPosition line 1) source.toList (.ok tokens.toList) := by
  rw [←lexMixed_iff]
  cases lexMixed path source line <;> simp [Except.map]

theorem lex_error_iff :
    lex path source line = .error err ↔ Scan false path (.atPosition line 1) source.toList (.error err) := by
  rw [←lex_iff]
  cases lex path source line <;> simp [Except.map]

theorem lexMixed_error_iff :
    lexMixed path source line = .error err ↔ Scan true path (.atPosition line 1) source.toList (.error err) := by
  rw [←lexMixed_iff]
  cases lexMixed path source line <;> simp [Except.map]

end ViveProofs.Grammar.Lexer
