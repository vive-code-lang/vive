-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Directive
import ViveProofs.Grammar.Lexer.Transition

/-! Detect the first visible token within a row's byte span,
    using exactly the maximal tokens and trivia of the mixed lexer.
    A token extending past the supplied boundary cannot trigger a
    declaration prepass. -/
namespace ViveProofs.Parser.Family.Directive
open Vive.Surface.Frame.FamilyDirective (nextWord)
open Text (Suffix width)
open Grammar.Lexer (Longest select)

inductive First : List Char → Nat → String → Prop
  | visible (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
      (live : piece ≠ []) (fit : width piece ≤ available) (show_ : (select true c cs).visible) :
      First (c::cs) available (String.mk piece)
  | trivia (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
      (live : piece ≠ []) (fit : width piece ≤ available) (hidden : (select true c cs).visible = false)
      (next_ : First rest (available-width piece) word) : First (c::cs) available word

theorem First.room (h : First chars bytes word) : 0 < bytes := by
  cases h with
  | visible _ live fit _ | trivia _ live fit _ _ => exact Nat.lt_of_lt_of_le (Text.width_pos live) fit

private theorem First.consume (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
    (live : piece ≠ []) :
    First (c::cs) n word ↔ width piece ≤ n ∧
      if (select true c cs).visible then String.mk piece = word else First rest (n-width piece) word := by
  constructor
  · intro seen
    cases seen with
    | visible found _ fit vis =>
      obtain ⟨rfl,rfl⟩ := best.unique found
      exact ⟨fit,by simp [vis]⟩
    | trivia found _ fit hidden next_ =>
      obtain ⟨rfl,rfl⟩ := best.unique found
      exact ⟨fit,by simpa [hidden] using next_⟩
  · rintro ⟨fit,word_⟩
    split at word_
    · rename_i vis; subst word; exact .visible best live fit vis
    · rename_i hidden; exact .trivia best live fit (Bool.eq_false_iff.mpr hidden) word_

theorem next_iff (input : Suffix src pos chars) (n : Nat) :
    nextWord src (pos+n) pos = .ok (some word) ↔ First chars n word := by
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
      if i > pos+n then .ok none else if t.isSome then .ok t else nextWord src (pos+n) i
    rcases Grammar.Lexer.scanStep_effect (path:="") (mode:=true) (line:=1) (col:=1) input k with
      ⟨miss,err⟩ | ⟨piece,rest,best,live,step⟩
    · rw [err]
      constructor
      · intro bad; cases bad
      · intro bad; cases bad with
        | visible best | trivia best => exact (best.exists miss).elim
    · rw [step,Grammar.Lexer.resumed,First.consume best live]
      by_cases fits : width piece ≤ n
      · have ok : ¬pos + width piece > pos+n := by omega
        simp only [k,if_neg ok,Grammar.Lexer.Category.emitted,fits,true_and]
        cases (select true c cs).visible
        · simp only [Bool.false_eq_true,↓reduceIte,Option.isSome_none]
          rw [show pos+n = (pos+width piece) + (n-width piece) by omega]
          exact next_iff (Suffix.advance (best.split ▸ input)) (n-width piece)
        · simp
      · have outside : pos + width piece > pos+n := by omega
        simp [k,fits,outside]
termination_by n
decreasing_by have := Text.width_pos live; omega

end ViveProofs.Parser.Family.Directive
