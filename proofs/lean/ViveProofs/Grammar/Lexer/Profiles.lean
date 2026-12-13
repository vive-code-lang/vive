-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Locations

/-! A successful ordinary lexical scan has the same tokens, positions
    and end marker in the mixed profile. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token lex lexMixed)

private def special (c : Char) := c = '#' ∨ Quote c ∨ c = '$'

private instance (c : Char) : Decidable (special c) := by unfold special; infer_instance

private theorem plain_head (h : Lexeme false (c :: cs)) : ¬special c := by
  intro mark
  cases h with
  | binary _ => exact (by decide : ¬special 'b') mark
  | name n =>
    have init : Lexical.Initial c := n.1
    unfold Lexical.Initial at init
    rcases mark with rfl | (rfl | rfl) | rfl <;> contradiction
  | number n =>
    have d := n.first
    rcases mark with rfl | (rfl | rfl) | rfl <;> contradiction
  | punctuation p =>
    rcases p.begins with m | ⟨disabled, _⟩
    · have all : ∀ c ∈ singles, ¬special c := by decide +kernel
      exact all c m mark
    · contradiction
  | quoted no _ _ => contradiction

private theorem Lexeme.enable (h : Lexeme false w) : Lexeme true w := by
  cases h with
  | binary b => exact .binary b
  | name n => exact .name n
  | number n => exact .number n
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
    | inclusive => exact .inclusive

private theorem restricted (h : Lexeme true (c :: cs)) (plain : ¬special c) : Lexeme false (c :: cs) := by
  cases h with
  | binary b => exact .binary b
  | name n => exact .name n
  | number n => exact .number n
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
    | inclusive => exact .inclusive

private theorem plain_initial (best : Longest ((select false c cs).form false c) (c :: cs) w rest) :
    ¬special c := by
  intro mark
  have category : select false c cs = .token := by
    rcases mark with rfl | (rfl | rfl) | rfl <;> simp [select]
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

private theorem lift_word (best : Longest (Lexeme false) (c :: cs) w r) (h : ¬special c) :
    Longest (Lexeme true) (c :: cs) w r := by
  refine ⟨best.split, best.valid.enable, ?_⟩
  intro alt rest split valid
  apply best.longest _ _ split
  cases alt with
  | nil => exact (Lexeme.not_nil valid).elim
  | cons x xs =>
    cases (List.cons.inj split).1
    exact restricted valid h

private theorem lift_best (best : Longest (kind.form false c) (c :: cs) w r) (h : ¬special c) :
    Longest (Category.form kind true c) (c :: cs) w r := by
  cases kind <;> first | exact best | exact lift_word best h

theorem Scan.mixed (h : Scan false path site src (.ok ts)) : Scan true path site src (.ok ts) := by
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
      rw [←eq]
      exact .consume (eq.symm ▸ lift_best best plain) live (ih rfl)

theorem lexMixed_of_lex (h : lex path src first = .ok ts) :
    lexMixed path src first = .ok ts :=
  lexMixed_ok_iff.mpr ((lex_ok_iff.mp h).mixed)

end ViveProofs.Grammar.Lexer
