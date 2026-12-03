-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arithmetic
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.CoreSyntax.Unicode.Sentence

/-! Arithmetic in a template uses the physical Core two-word
    directive. A mode marker inserted into an emitted file selects
    precisely the mode it names. -/
namespace ViveProofs.Parser.Family
open Vive.Source (WordArithmetic)
open Vive.Surface.Frame (arithmeticMode? arithmeticLine)
open CoreSyntax.Unicode (Sentence)

namespace Mode

def keyword := "arithmetic"

def word : WordArithmetic → String
  | .checked => "checked"
  | .wrapping => "wrapping"

def Selects (row : String) (mode : WordArithmetic) :=
  Directive.Starts row.toList keyword ∧ Sentence row.toList [keyword,word mode]

theorem selects_iff (row : String) : arithmeticMode? row.toSubstring = some mode ↔ Selects row mode := by
  unfold Selects keyword arithmeticMode?
  rw [←CoreSyntax.Unicode.tokens_iff,←Directive.starts_row]
  unfold Vive.Source.tokens
  by_cases head : Vive.Surface.Frame.FamilyDirective.starts row.toSubstring "arithmetic"
  · simp only [head,Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and]
    cases mode <;> split <;> simp_all [word]
  · simp [head]

open CoreSyntax.Unicode (Word)

private theorem directive (xs : List Char) : Word {} (keyword.toList ++ ' ' :: xs) keyword.toList (' ' :: xs) := by
  repeat' first | apply Word.char | apply Word.stop | decide

private theorem body (mode : WordArithmetic) : Sentence (word mode).toList [word mode] := by
  cases mode <;> refine Sentence.word (next:=[]) ?_ .eof
  all_goals repeat' first | apply Word.char | exact Word.eof | decide

theorem marker (mode : WordArithmetic) : arithmeticMode? (arithmeticLine mode).toSubstring = some mode := by
  rw [selects_iff]
  have text : (arithmeticLine mode).toList = keyword.toList ++ ' ' :: (word mode).toList := by cases mode <;> rfl
  refine ⟨⟨_,text,.inl rfl⟩,?_⟩
  rw [text]
  exact .word (directive _) (.gap (by decide) (body mode))

end Mode

end ViveProofs.Parser.Family
