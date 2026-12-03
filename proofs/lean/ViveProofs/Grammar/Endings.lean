-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexical

/-! A syntax rule can guarantee a final semicolon or closing brace,
    or preserve a preceding one when its yield is empty. The check
    explores the suffix of each alternative. Recursive references
    decrease the search depth. A positive answer covers every finite
    derivation, regardless of its depth. -/
namespace ViveProofs.Grammar.Delimiters
open Vive.Surface (Token)
open Lexical (vocabulary)

def mark (s : String) := s == ";" || s == "}"

def last (xs : List Token) (init : Bool) := xs.foldl (fun _ t => mark t.text) init

def ends (g : Rules) (depth : Nat) (r : Rule) (strict : Bool) : Bool :=
  match r with
  | .literal s => mark s
  | .token _ => false
  | .ref n => match depth,g.lookup n with
    | k+1, some body => ends g k body strict
    | _, _ => false
  | .seq a b => ends g depth b true || (ends g depth b false && ends g depth a strict)
  | .alt a b => ends g depth a strict && ends g depth b strict
  | .optional a | .many a => !strict && ends g depth a false
termination_by (depth,sizeOf r)

theorem last_mark (h : Derives g vocabulary r xs) (ok : ends g n r strict)
    (prior : strict ∨ (init : Bool)) : last xs init := by
  induction h generalizing n strict init with
  | literal h =>
    rw [ends] at ok
    simpa [last,beq_iff_eq.mp h] using ok
  | token _ => rw [ends] at ok; contradiction
  | ref hit _ ih =>
    cases n with
    | zero => simp [ends] at ok
    | succ n => simp [ends,hit] at ok; exact ih ok prior
  | seq _ _ first second =>
    rw [ends,Bool.or_eq_true,Bool.and_eq_true] at ok
    unfold last
    rw [List.foldl_append]
    rcases ok with ok | ⟨next,start⟩
    · exact second ok (.inl rfl)
    · exact second next (.inr (first start prior))
  | left _ ih =>
    rw [ends,Bool.and_eq_true] at ok
    exact ih ok.1 prior
  | right _ ih =>
    rw [ends,Bool.and_eq_true] at ok
    exact ih ok.2 prior
  | absent | nil =>
    rw [ends,Bool.and_eq_true] at ok
    simp_all [last]
  | present _ ih =>
    rw [ends,Bool.and_eq_true] at ok
    cases strict
    · exact ih ok.2 prior
    · cases ok.1
  | more _ _ first second =>
    have start := ok
    rw [ends,Bool.and_eq_true] at start
    cases strict
    · unfold last
      rw [List.foldl_append]
      exact second ok (.inr (first start.2 prior))
    · cases start.1

end ViveProofs.Grammar.Delimiters
