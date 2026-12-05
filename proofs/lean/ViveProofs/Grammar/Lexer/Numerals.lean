-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Matching

/-! Integer-token boundaries under S-LEX-001. A token begins with a
    decimal digit or a lowercase 0x followed by a hexadecimal digit.
    A separator belongs to the token exactly between successive digits. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

inductive DigitTail (hex : Bool) : List Char → Prop
  | nil : DigitTail hex []
  | digit (d : Digit hex c) (more : DigitTail hex cs) : DigitTail hex (c :: cs)
  | separated (d : Digit hex c) (more : DigitTail hex cs) : DigitTail hex ('_' :: c :: cs)

def Digits (hex : Bool) : Spelling
  | [] => False
  | c :: cs => Digit hex c ∧ DigitTail hex cs

inductive Numeral : List Char → Prop
  | decimal (digits : Digits false cs) : Numeral cs
  | hex (digits : Digits true cs) : Numeral ('0' :: 'x' :: cs)

private theorem no_sep (hex : Bool) : ¬Digit hex '_' := by cases hex <;> decide

private theorem DigitTail.plain (h : DigitTail hex cs) : Run Plain cs := by
  induction h with
  | nil => simp [Run]
  | digit d _ ih => exact List.forall_mem_cons.mpr ⟨d.plain, ih⟩
  | separated d _ ih => exact List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_cons.mpr ⟨d.plain, ih⟩⟩

private theorem Digits.plain (h : Digits hex cs) : Run Plain cs := by
  cases cs with
  | nil => contradiction
  | cons c cs => exact List.forall_mem_cons.mpr ⟨h.1.plain, h.2.plain⟩

theorem Numeral.plain (h : Numeral cs) : Run Plain cs := by
  cases h with
  | decimal ds => exact ds.plain
  | hex ds => exact List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_cons.mpr ⟨by decide, ds.plain⟩⟩

private def HasDigit (hex : Bool) (cs : List Char) := ∃ c rest, cs = c :: rest ∧ Digit hex c

private theorem separator (h : Suffix s i (c :: cs)) :
    (lead c == ascii '_' && numericDigit (byteAt s (i+1)) hex) ↔ c = '_' ∧ HasDigit hex cs := by
  simp only [Bool.and_eq_true, beq_iff_eq, lead_eq (d := '_') (by decide)]
  constructor <;> rintro ⟨rfl, d⟩
  · exact ⟨rfl, ((h.forward (by decide)).has_digit).mp d⟩
  · exact ⟨rfl, ((h.forward (by decide)).has_digit).mpr d⟩

private theorem DigitTail.peel (hit : Digit hex c) (tail : DigitTail hex (c :: w)) : DigitTail hex w := by
  cases tail with
  | digit _ h => exact h
  | separated => exact (no_sep _ hit).elim

private theorem DigitTail.peelPair (tail : DigitTail hex ('_' :: c :: w)) : DigitTail hex w := by
  cases tail with
  | digit d _ => exact (no_sep _ d).elim
  | separated _ h => exact h

private theorem DigitTail.stop (digit : ¬Digit hex c) (sep : ¬(c = '_' ∧ HasDigit hex cs)) :
    Longest (DigitTail hex) (c :: cs) [] (c :: cs) := by
  apply Longest.stop .nil
  intro w r split tail
  cases tail with
  | digit d _ => exact digit d
  | separated d _ => exact sep ⟨rfl, _, _, split, d⟩

theorem numberEnd_longest (i : Offset start) (h : Suffix s i.val cs) :
    ∃ token rest, Longest (DigitTail hex) cs token rest ∧ (numberEnd s hex i).val = i.val + width token := by
  cases cs with
  | nil =>
    refine ⟨[], [], Longest.empty .nil, ?_⟩
    rw [numberEnd, dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    rfl
  | cons c cs =>
    rw [numberEnd, dif_pos h.inside, h.getByte]
    dsimp only
    split
    · rename_i hit
      have d := (lead_numeric _ _).mp hit
      obtain ⟨w, tail, best, bound⟩ := numberEnd_longest (hex := hex) (i.add 1) (h.forward d.ascii)
      refine ⟨c :: w, tail, best.prepend (.digit d best.valid) (fun _ _ _ v => v.peel d), ?_⟩
      rw [bound, width_cons, d.ascii.size, ←Nat.add_assoc]
      rfl
    split
    · rename_i miss hit
      obtain ⟨rfl, c, cs, rfl, d⟩ := (separator h).mp hit
      have first := h.forward (by decide)
      obtain ⟨w, tail, best, bound⟩ := numberEnd_longest (hex := hex) (i.add 2) (first.forward d.ascii)
      refine ⟨'_' :: c :: w, tail, best.prependTwo (.separated d best.valid) (fun _ v => v.peelPair), ?_⟩
      rw [bound, width_cons, width_cons, d.ascii.size]
      change i.val + 2 + width w = i.val + (1 + (1 + width w))
      omega
    · rename_i miss stop
      exact ⟨[], _, DigitTail.stop (fun d => miss ((lead_numeric _ _).mpr d))
        (fun d => stop ((separator h).mpr d)), rfl⟩
termination_by cs.length

theorem digits_longest (i : Offset start) (h : Suffix s i.val (c :: cs)) (first : Digit hex c) :
    ∃ token rest, Longest (Digits hex) (c :: cs) token rest ∧ (numberEnd s hex i).val = i.val + width token := by
  rw [numberEnd, dif_pos h.inside, h.getByte]
  dsimp only
  rw [if_pos ((lead_numeric _ _).mpr first)]
  obtain ⟨w, tail, best, bound⟩ := numberEnd_longest (hex := hex) (i.add 1) (h.forward first.ascii)
  refine ⟨c :: w, tail, best.prepend ⟨first, best.valid⟩ (fun _ _ _ v => v.2), ?_⟩
  rw [bound, width_cons, first.ascii.size, ←Nat.add_assoc]
  rfl

def HexHead (cs : List Char) := ∃ d ds, cs = '0' :: 'x' :: d :: ds ∧ Digit true d

theorem hex_head (h : Suffix s i (c :: cs)) :
    (lead c == ascii '0' && byteAt s (i+1) == ascii 'x' && hexDigit (byteAt s (i+2))) ↔
      HexHead (c :: cs) := by
  simp only [Bool.and_eq_true, beq_iff_eq, lead_eq (d := '0') (by decide)]
  constructor
  · rintro ⟨⟨rfl, x⟩, d⟩
    have after := h.forward (by decide)
    have got := (after.head_eq (c := 'x') (by decide) (by decide)).mp x
    cases cs with
    | nil => contradiction
    | cons a cs =>
      cases Option.some.inj got
      obtain ⟨v, vs, rfl, digit⟩ := ((after.forward (by decide)).has_digit (hex := true)).mp d
      exact ⟨v, vs, rfl, digit⟩
  · rintro ⟨d, ds, eq, digit⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have after := h.forward (by decide)
    exact ⟨⟨rfl, (after.head_eq (c := 'x') (by decide) (by decide)).mpr rfl⟩,
      ((after.forward (by decide)).has_digit (hex := true)).mpr ⟨_, _, rfl, digit⟩⟩

theorem Numeral.without_hex (h : Numeral w) (no : ¬HexHead (w ++ tail)) : Digits false w := by
  cases h with
  | decimal d => exact d
  | @hex cs d =>
    cases cs with
    | nil => contradiction
    | cons a cs => exact (no ⟨_, _, rfl, d.1⟩).elim

theorem Numeral.with_hex (h : Numeral ('0' :: 'x' :: w)) : Digits true w := by
  cases h with
  | hex d => exact d
  | decimal d =>
    cases d.2 with
    | digit bad _ => exact ((by decide : ¬Digit false 'x') bad).elim

theorem digit_not_letter (d : Digit false c) : ¬letter (lead c) := by
  rw [lead_letter]
  intro initial
  unfold Digit at d
  simp only [Bool.false_eq_true, false_and, or_false] at d
  have lower : 48 ≤ c.toNat := d.1
  have upper : c.toNat ≤ 57 := d.2
  rcases initial with ⟨hi, _⟩ | ⟨hi, _⟩ | rfl
  · change 65 ≤ c.toNat at hi
    omega
  · change 97 ≤ c.toNat at hi
    omega
  · exact (by decide : ¬('_'.toNat ≤ 57)) upper

end ViveProofs.Grammar.Lexer
