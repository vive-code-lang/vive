-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Directive
import ViveProofs.Grammar.Lexer.Transition

/-! Count visible tokens within a row's byte span. Trivia takes space
    without advancing the token index. The last token must fit. -/
namespace ViveProofs.Parser.Family.Directive
open Vive.Surface.Frame.FamilyDirective (nextWord)
open Text (Suffix width)
open Grammar.Lexer (Longest select)

inductive WordAt : List Char → Nat → Nat → String → Prop
  | visible (best : Longest ((select c cs).form c) (c::cs) piece rest)
      (live : piece ≠ []) (fit : width piece ≤ available) (here : (select c cs).visible ∧ skip = 0) :
      WordAt (c::cs) available skip (String.mk piece)
  | advance (best : Longest ((select c cs).form c) (c::cs) piece rest)
      (live : piece ≠ []) (fit : width piece ≤ available) (later : ¬ ((select c cs).visible ∧ skip = 0))
      (more : WordAt rest (available-width piece) (if (select c cs).visible then skip-1 else skip) word) :
      WordAt (c::cs) available skip word

abbrev First (chars : List Char) (n : Nat) := WordAt chars n 0

theorem WordAt.room (h : WordAt chars bytes skip word) : 0 < bytes := by
  cases h with
  | visible _ live fit _ | advance _ live fit _ _ => exact Nat.lt_of_lt_of_le (Text.width_pos live) fit

private theorem WordAt.consume (best : Longest ((select c cs).form c) (c::cs) piece rest)
    (live : piece ≠ []) :
    WordAt (c::cs) n skip word ↔ width piece ≤ n ∧
      if (select c cs).visible ∧ skip = 0 then String.mk piece = word else
        WordAt rest (n-width piece) (if (select c cs).visible then skip-1 else skip) word := by
  constructor
  · intro seen
    cases seen with
    | visible found _ fit here =>
      obtain ⟨rfl,rfl⟩ := best.unique found
      exact ⟨fit,by simp [here]⟩
    | advance found _ fit later more =>
      obtain ⟨rfl,rfl⟩ := best.unique found
      exact ⟨fit,by simpa only [if_neg later] using more⟩
  · rintro ⟨fit,word_⟩
    split at word_
    · rename_i here; subst word; exact .visible best live fit here
    · rename_i later; exact .advance best live fit later word_

theorem next_iff (input : Suffix src pos chars) (n : Nat) (skip := 0) :
    nextWord src (pos+n) pos skip = .ok (some word) ↔ WordAt chars n skip word := by
  cases chars with
  | nil =>
    rw [nextWord,dif_neg (by rw [input.empty]; omega)]
    constructor <;> intro h <;> cases h
  | cons c cs =>
    by_cases space : n = 0
    · rw [nextWord,dif_neg (by omega)]
      constructor
      · intro bad; cases bad
      · intro bad; have := bad.room; omega
    rw [nextWord,dif_pos (show pos < src.utf8ByteSize ∧ pos < pos+n from ⟨input.inside,by omega⟩)]
    let k : Grammar.Lexer.Continue (Option String) := fun i _ _ t =>
      if i > pos+n then .ok none else if t.isSome && skip == 0 then .ok t
      else nextWord src (pos+n) i (if t.isSome then skip-1 else skip)
    rcases Grammar.Lexer.scanStep_effect (path:="") (line:=1) (col:=1) input k with
      ⟨miss,err⟩ | ⟨piece,rest,best,live,step⟩
    · rw [err]
      constructor
      · intro bad; cases bad
      · intro bad; cases bad with
        | visible best | advance best => exact (best.exists miss).elim
    · rw [step,Grammar.Lexer.resumed,WordAt.consume best live]
      by_cases fits : width piece ≤ n
      · have ok : ¬pos + width piece > pos+n := by omega
        simp only [k,if_neg ok,Grammar.Lexer.Category.emitted,fits,true_and]
        have go (m) := next_iff (word:=word) (Suffix.advance (best.split ▸ input)) (n-width piece) m
        rw [show pos+width piece + (n-width piece) = pos+n by omega] at go
        cases (select c cs).visible
        · simpa only [Bool.false_eq_true,↓reduceIte,Option.isSome_none,Bool.false_and,false_and] using go skip
        · by_cases here : skip = 0
          · simp [here]
          · simpa [here] using go (skip-1)
      · have outside : pos + width piece > pos+n := by omega
        simp [k,fits,outside]
termination_by n
decreasing_by have := Text.width_pos live; omega

end ViveProofs.Parser.Family.Directive
