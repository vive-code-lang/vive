-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Locations

/-! The profiles agree on successful ordinary lexing when a decimal
    extension cannot begin at any boundary visited by the ordinary scan. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token lex lexMixed)

/-- No ordinary scan boundary begins a complete decimal fraction or
    exponent. Contents of comments and identifiers are irrelevant. -/
def SameNumbers (src : List Char) := ∀ before rest, Visited false src before rest →
  Missing (fun cs => Lexical.Floating (String.mk cs)) rest

private def special (c : Char) := c = '#' ∨ Quote c ∨ c = '$' ∨ c = '~'

private instance (c : Char) : Decidable (special c) := by unfold special; infer_instance

private theorem plain_head (h : Lexeme false (c :: cs)) : ¬special c := by
  intro mark
  cases h with
  | name n =>
    have init : Lexical.Initial c := n.1
    unfold Lexical.Initial at init
    rcases mark with rfl | (rfl | rfl) | rfl | rfl <;> contradiction
  | number n =>
    have d := n.first
    rcases mark with rfl | (rfl | rfl) | rfl | rfl <;> contradiction
  | punctuation p =>
    rcases p.begins with m | ⟨disabled, _⟩
    · have all : ∀ c ∈ singles, ¬special c := by decide +kernel
      exact all c m mark
    · contradiction
  | quoted no _ _ => contradiction

private theorem Lexeme.enable (h : Lexeme false w) : Lexeme true w := by
  cases h with
  | name n => exact .name n
  | number n => exact .number (.integer (numeric_false ▸ n))
  | quoted no _ _ => contradiction
  | punctuation p =>
    apply Lexeme.punctuation
    cases p with
    | one h =>
      rcases h with h | ⟨no, _⟩
      · exact .one (.inl h)
      · contradiction
    | two h => exact .two h
    | three h => exact .three h

private theorem restricted (h : Lexeme true (c :: cs)) (plain : ¬special c)
    (no : ¬Lexical.Floating (String.mk (c :: cs))) : Lexeme false (c :: cs) := by
  cases h with
  | name n => exact .name n
  | number n =>
    cases n with
    | integer n => exact .number (.integer n)
    | float _ fl => exact (no fl).elim
  | quoted _ q _ => exact (plain (.inr (.inl q))).elim
  | punctuation p =>
    apply Lexeme.punctuation
    cases p with
    | one h =>
      rcases h with h | ⟨_, m⟩
      · exact .one (.inl h)
      · exact (plain (.inr (.inr m))).elim
    | two h => exact .two h
    | three h => exact .three h

private theorem plain_initial (best : Longest ((select false c cs).form false c) (c :: cs) w rest) :
    ¬special c := by
  intro mark
  have category : select false c cs = .token := by
    rcases mark with rfl | (rfl | rfl) | rfl | rfl <;> simp [select]
  rw [category] at best
  cases w with
  | nil => exact Lexeme.not_nil best.valid
  | cons x xs =>
    cases (List.cons.inj best.split).1
    exact plain_head best.valid mark

private theorem select_eq (h : ¬special c) : select true c cs = select false c cs := by
  have hash : c ≠ '#' := fun eq => h (.inl eq)
  have quote : ¬Quote c := fun eq => h (.inr (.inl eq))
  simp [select, hash, quote]

private theorem lift_word (best : Longest (Lexeme false) (c :: cs) w r) (h : ¬special c)
    (no : Missing (fun w => Lexical.Floating (String.mk w)) (c :: cs)) :
    Longest (Lexeme true) (c :: cs) w r := by
  refine ⟨best.split, best.valid.enable, ?_⟩
  intro alt rest split valid
  apply best.longest _ _ split
  cases alt with
  | nil => exact (Lexeme.not_nil valid).elim
  | cons x xs =>
    cases (List.cons.inj split).1
    exact restricted valid h (no _ _ split)

private theorem lift_best (best : Longest (kind.form false c) (c :: cs) w r) (h : ¬special c)
    (no : Missing (fun w => Lexical.Floating (String.mk w)) (c :: cs)) :
    Longest (Category.form kind true c) (c :: cs) w r := by
  cases kind <;> first | exact best | exact lift_word best h no

theorem Scan.mixed (h : Scan false path site src (.ok ts)) (same : SameNumbers src) : Scan true path site src (.ok ts) := by
  generalize ok : Except.ok ts = result at h
  induction h generalizing ts with
  | eof => exact .eof
  | reject _ => cases ok
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | error _ => cases ok
    | ok tokens =>
      have plain := plain_initial best
      have eq := select_eq (cs := cs) plain
      have restSame : SameNumbers rest := fun _ _ visit => same _ _ (.skip best live visit)
      rw [←eq]
      exact .consume (eq.symm ▸ lift_best best plain (same _ _ .start)) live (ih restSame rfl)

theorem lexMixed_of_lex (h : lex path src first = .ok ts) (same : SameNumbers src.toList) :
    lexMixed path src first = .ok ts :=
  lexMixed_ok_iff.mpr ((lex_ok_iff.mp h).mixed same)

end ViveProofs.Grammar.Lexer
