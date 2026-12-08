-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arithmetic
import ViveProofs.Text.Join
import ViveProofs.Parser.Cursor
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.CoreSyntax.Unicode.Sentence

/-! Arithmetic in a template uses the physical Core arithmetic
    directive. A mode marker inserted into an emitted file selects
    precisely the mode it names. -/
namespace ViveProofs.Parser.Family
open Vive.Source (WordArithmetic ArithmeticMode)
open Vive.Surface.Frame (arithmeticMode? arithmeticLine)
open CoreSyntax.Unicode (Sentence)

namespace Mode

def keyword := "arithmetic"

def word : WordArithmetic → String
  | .checked => "checked"
  | .wrapping => "wrapping"

def words (mode : ArithmeticMode) :=
  word mode.word :: (if mode.ambient then ["ambient"] else [])

theorem read_iff : ArithmeticMode.read? s ambient = some mode ↔ s = word mode.word ∧ ambient = mode.ambient := by
  obtain ⟨m,a⟩ := mode
  cases m <;> unfold ArithmeticMode.read? <;> split <;> simp_all [word]

theorem parse_iff : ArithmeticMode.parse? xs = some mode ↔ xs = words mode := by
  obtain ⟨m,a⟩ := mode
  cases a <;> unfold ArithmeticMode.parse? <;> split <;> simp_all [read_iff,words]

open Vive.Surface (Cursor)

def ArithmeticPolicy (s : Cursor) (mode : ArithmeticMode) (t : Cursor) :=
  let ambient := (token (advance s)).text == "ambient"
  ArithmeticMode.read? (token s).text ambient = some mode ∧ (if ambient then advance (advance s) else advance s) = t

theorem arithmetic_policy_iff {m : ArithmeticMode} : Reads Vive.Surface.Frame.Logical.arithmeticPolicy s m t ↔ ArithmeticPolicy s m t := by
  by_cases h : (token (advance s)).text = "ambient"
  · cases e : ArithmeticMode.read? (token s).text true <;>
      simp [Vive.Surface.Frame.Logical.arithmeticPolicy,ArithmeticPolicy,h,e,accept_bind,and_assoc,eq_comm,and_comm]
  · have no : ((token (advance s)).text == "ambient") = false := by simp [h]
    cases e : ArithmeticMode.read? (token s).text false <;>
      simp [Vive.Surface.Frame.Logical.arithmeticPolicy,ArithmeticPolicy,no,h,e,accept_bind,and_assoc]

def Selects (row : String) (mode : ArithmeticMode) :=
  (Directive.Starts row.toList "defaults" ∧ Vive.Surface.Frame.Logical.defaultsPolicy row = .ok mode) ∨
  (¬Directive.Starts row.toList "defaults" ∧ Directive.Starts row.toList keyword ∧ Sentence row.toList (keyword :: words mode))

theorem selects_iff (row : String) : arithmeticMode? row.toSubstring = some mode ↔ Selects row mode := by
  unfold Selects keyword arithmeticMode?
  simp only [←CoreSyntax.Unicode.tokens_iff,←Directive.starts_row]
  by_cases combined : Vive.Surface.Frame.FamilyDirective.starts row.toSubstring "defaults"
  · simp only [combined,↓reduceIte,true_and,not_true_eq_false,false_and,or_false]
    have eq : row.toSubstring.toString = row := by
      have src := Text.Suffix.start row
      have h : Text.Suffix row 0 (row.toList ++ []) := by simpa using src
      change row.extract ⟨0⟩ ⟨row.utf8ByteSize⟩ = _
      rw [src.size,h.extract]; rfl
    rw [eq]
    cases e : Vive.Surface.Frame.Logical.defaultsPolicy row <;> simp [e,Except.toOption]
  simp only [combined,Bool.false_eq_true,↓reduceIte,false_and,not_false_eq_true,true_and,false_or]
  unfold Vive.Source.tokens
  by_cases head : Vive.Surface.Frame.FamilyDirective.starts row.toSubstring "arithmetic"
  · simp only [head,Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and]
    split <;> simp_all [parse_iff]
  · simp [head]

open CoreSyntax.Unicode (Word)

private theorem directive (xs : List Char) : Word {} (keyword.toList ++ ' ' :: xs) keyword.toList (' ' :: xs) := by
  repeat' first | apply Word.char | apply Word.stop | decide

private theorem plain (mode : WordArithmetic) : Sentence (word mode).toList [word mode] := by
  cases mode <;> refine Sentence.word (next:=[]) ?_ .eof
  all_goals repeat' first | apply Word.char | exact Word.eof | decide

private theorem prefix_ (w : WordArithmetic) (xs : List Char) :
    Word {} ((word w).toList ++ ' ' :: xs) (word w).toList (' ' :: xs) := by
  cases w <;> repeat' first | apply Word.char | apply Word.stop | decide

private theorem suffix : Sentence "ambient".toList ["ambient"] := by
  refine Sentence.word (next:=[]) ?_ .eof
  repeat' first | apply Word.char | exact Word.eof | decide

private theorem body (mode : ArithmeticMode) : Sentence mode.text.toList (words mode) := by
  obtain ⟨w,a⟩ := mode
  cases a
  · have text : ArithmeticMode.text ⟨w,false⟩ = word w := by cases w <;> rfl
    rw [text]
    exact plain w
  · have text : (ArithmeticMode.text ⟨w,true⟩).toList = (word w).toList ++ ' ' :: "ambient".toList := by
      cases w <;> rfl
    rw [text]
    cases w
    · exact .word (prefix_ .checked _) (.gap (by decide) suffix)
    · exact .word (prefix_ .wrapping _) (.gap (by decide) suffix)

theorem marker (mode : ArithmeticMode) : arithmeticMode? (arithmeticLine mode).toSubstring = some mode := by
  rw [selects_iff]
  have text : (arithmeticLine mode).toList = keyword.toList ++ ' ' :: mode.text.toList := by simp [arithmeticLine,keyword]
  refine .inr ⟨?_,⟨_,text,.inl rfl⟩,?_⟩
  · rintro ⟨_,eq,_⟩
    rw [text] at eq
    have diff := congrArg List.head? eq
    simp [keyword] at diff
  rw [text]
  exact .word (directive _) (.gap (by decide) (body mode))

end Mode

end ViveProofs.Parser.Family
