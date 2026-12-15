-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Matching
import ViveProofs.Grammar.Lexer.Spans

/-! Integer-token boundaries under S-LEX-001. A token begins with a
    decimal digit or a lowercase 0x or 0b followed by a digit in that base.
    A separator belongs to the token exactly between successive digits. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

inductive DigitTail (pre : Option RadixPrefix) : List Char → Prop
  | nil : DigitTail pre []
  | digit (d : Digit pre c) (more : DigitTail pre cs) : DigitTail pre (c :: cs)
  | separated (d : Digit pre c) (more : DigitTail pre cs) : DigitTail pre ('_' :: c :: cs)

def Digits (pre : Option RadixPrefix) : Spelling
  | [] => False
  | c :: cs => Digit pre c ∧ DigitTail pre cs

inductive Numeral : List Char → Prop
  | decimal (digits : Digits none cs) : Numeral cs
  | prefixed (p : RadixPrefix) (digits : Digits (some p) cs) : Numeral ('0' :: marker p :: cs)

private theorem no_sep (pre : Option RadixPrefix) : ¬Digit pre '_' := by rcases pre with _ | (_ | _) <;> decide

theorem Digits.each (h : Digits pre cs) (one : ∀ {c}, Digit pre c → f c) (sep : f '_') :
    Run f cs := by
  have tail {xs} (t : DigitTail pre xs) : Run f xs := by
    induction t with
    | nil => simp [Run]
    | digit d _ ih => exact List.forall_mem_cons.mpr ⟨one d,ih⟩
    | separated d _ ih => exact List.forall_mem_cons.mpr ⟨sep,List.forall_mem_cons.mpr ⟨one d,ih⟩⟩
  cases cs with
  | nil => contradiction
  | cons _ _ => exact List.forall_mem_cons.mpr ⟨one h.1,tail h.2⟩

theorem Numeral.each (h : Numeral cs) (one : ∀ {pre c}, Digit pre c → f c)
    (sep : f '_') (mark : ∀ p, f (marker p)) : Run f cs := by
  cases h with
  | decimal ds => exact ds.each one sep
  | prefixed p ds =>
    exact List.forall_mem_cons.mpr ⟨one (pre := none) (by decide),
      List.forall_mem_cons.mpr ⟨mark p,ds.each one sep⟩⟩

/-- A digit in any radix is a hexadecimal digit. The only other
    characters in a numeral are the separator and the lowercase prefix x. -/
theorem Numeral.excludes (h : Numeral cs) (m : Char) (clean : ¬Digit (some .hex) m ∧ m ≠ 'x' ∧ m ≠ '_') :
    m ∉ cs := by
  intro hit
  refine h.each (f := (m ≠ ·)) ?_ clean.2.2 ?_ m hit rfl
  · rintro pre _ (⟨lo,hi⟩ | ⟨rfl,h⟩) rfl
    · exact clean.1 (.inl ⟨lo,Nat.le_trans hi (by split <;> decide)⟩)
    · exact clean.1 (.inr ⟨rfl,h⟩)
  · rintro (_ | _) rfl <;> contradiction

theorem Numeral.plain (h : Numeral cs) : Run Plain cs :=
  h.each (fun d => d.plain) (by decide) (by intro p; cases p <;> decide)

private def HasDigit (pre : Option RadixPrefix) (cs : List Char) := ∃ c rest, cs = c :: rest ∧ Digit pre c

private theorem separator (h : Suffix s i (c :: cs)) :
    (lead c == ascii '_' && numericDigit (byteAt s (i+1)) pre) ↔ c = '_' ∧ HasDigit pre cs := by
  simp only [Bool.and_eq_true, beq_iff_eq, lead_eq (d := '_') (by decide)]
  constructor <;> rintro ⟨rfl, d⟩
  · exact ⟨rfl, ((h.forward (by decide)).has_digit).mp d⟩
  · exact ⟨rfl, ((h.forward (by decide)).has_digit).mpr d⟩

private theorem DigitTail.peel (hit : Digit pre c) (tail : DigitTail pre (c :: w)) : DigitTail pre w := by
  cases tail with
  | digit _ h => exact h
  | separated => exact (no_sep _ hit).elim

private theorem DigitTail.peelPair (tail : DigitTail pre ('_' :: c :: w)) : DigitTail pre w := by
  cases tail with
  | digit d _ => exact (no_sep _ d).elim
  | separated _ h => exact h

private theorem DigitTail.stop (digit : ¬Digit pre c) (sep : ¬(c = '_' ∧ HasDigit pre cs)) :
    Longest (DigitTail pre) (c :: cs) [] (c :: cs) := by
  apply Longest.stop .nil
  intro w r split tail
  cases tail with
  | digit d _ => exact digit d
  | separated d _ => exact sep ⟨rfl, _, _, split, d⟩

theorem numberEnd_longest (i : Offset start) (h : Suffix s i.val cs) :
    ∃ token rest, Longest (DigitTail pre) cs token rest ∧ (numberEnd s pre i).val = i.val + width token := by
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
      obtain ⟨w, tail, best, bound⟩ := numberEnd_longest (pre := pre) (i.add 1) (h.forward d.ascii)
      refine ⟨c :: w, tail, best.prepend (.digit d best.valid) (fun _ _ _ v => v.peel d), ?_⟩
      rw [bound, width_cons, d.ascii.size, ←Nat.add_assoc]
      rfl
    split
    · rename_i miss hit
      obtain ⟨rfl, c, cs, rfl, d⟩ := (separator h).mp hit
      have first := h.forward (by decide)
      obtain ⟨w, tail, best, bound⟩ := numberEnd_longest (pre := pre) (i.add 2) (first.forward d.ascii)
      refine ⟨'_' :: c :: w, tail, best.prependTwo (.separated d best.valid) (fun _ v => v.peelPair), ?_⟩
      rw [bound, width_cons, width_cons, d.ascii.size]
      change i.val + 2 + width w = i.val + (1 + (1 + width w))
      omega
    · rename_i miss stop
      exact ⟨[], _, DigitTail.stop (fun d => miss ((lead_numeric _ _).mpr d))
        (fun d => stop ((separator h).mpr d)), rfl⟩
termination_by cs.length

theorem digits_longest (i : Offset start) (h : Suffix s i.val (c :: cs)) (first : Digit pre c) :
    ∃ token rest, Longest (Digits pre) (c :: cs) token rest ∧ (numberEnd s pre i).val = i.val + width token := by
  rw [numberEnd, dif_pos h.inside, h.getByte]
  dsimp only
  rw [if_pos ((lead_numeric _ _).mpr first)]
  obtain ⟨w, tail, best, bound⟩ := numberEnd_longest (pre := pre) (i.add 1) (h.forward first.ascii)
  refine ⟨c :: w, tail, best.prepend ⟨first, best.valid⟩ (fun _ _ _ v => v.2), ?_⟩
  rw [bound, width_cons, first.ascii.size, ←Nat.add_assoc]
  rfl

def PrefixHead (p : RadixPrefix) (cs : List Char) :=
  ∃ d ds, cs = '0' :: marker p :: d :: ds ∧ Digit (some p) d

theorem marker_ascii (p : RadixPrefix) : Ascii (marker p) := by cases p <;> decide

theorem prefix_head (h : Suffix s i (c :: cs)) (p : RadixPrefix) :
    prefix? s i (lead c) = some p ↔ PrefixHead p (c :: cs) := by
  have nonzero : (marker p).toNat ≠ 0 := by cases p <;> decide
  rw [prefix_iff, lead_eq (d := '0') (by decide)]
  constructor
  · rintro ⟨rfl, x, d⟩
    have after := h.forward (by decide)
    have got := (after.head_eq (marker_ascii p) nonzero).mp x
    cases cs with
    | nil => contradiction
    | cons a cs =>
      cases Option.some.inj got
      obtain ⟨v, vs, rfl, digit⟩ := ((after.forward (marker_ascii p)).has_digit (pre := some p)).mp d
      exact ⟨v, vs, rfl, digit⟩
  · rintro ⟨d, ds, eq, digit⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have after := h.forward (by decide)
    exact ⟨rfl, (after.head_eq (marker_ascii p) nonzero).mpr rfl,
      ((after.forward (marker_ascii p)).has_digit (pre := some p)).mpr ⟨_, _, rfl, digit⟩⟩

theorem Numeral.without_prefix (h : Numeral w) (no : ∀ p, ¬PrefixHead p (w ++ tail)) : Digits none w := by
  cases h with
  | decimal d => exact d
  | @prefixed cs p d =>
    cases cs with
    | nil => contradiction
    | cons a cs => exact (no p ⟨_, _, rfl, d.1⟩).elim

theorem Numeral.with_prefix (h : Numeral ('0' :: marker p :: w)) : Digits (some p) w := by
  generalize eq : '0' :: marker p :: w = xs at h
  cases h with
  | prefixed q d =>
    obtain ⟨key,tail⟩ := List.cons.inj (List.cons.inj eq).2
    have same : p = q := by cases p <;> cases q <;> simp_all [marker]
    rw [same,tail]
    exact d
  | decimal d =>
    rw [←eq] at d
    cases p with
    | hex =>
      cases d.2 with
      | digit bad _ => exact ((by decide : ¬Digit none 'x') bad).elim
    | binary =>
      cases d.2 with
      | digit bad _ => exact ((by decide : ¬Digit none 'b') bad).elim

theorem digit_not_letter (d : Digit none c) : ¬letter (lead c) := by
  rw [lead_letter]
  intro initial
  unfold Digit at d
  simp at d
  have lower : 48 ≤ c.toNat := d.1
  have upper : c.toNat ≤ 57 := d.2
  rcases initial with ⟨hi, _⟩ | ⟨hi, _⟩ | rfl
  · change 65 ≤ c.toNat at hi
    omega
  · change 97 ≤ c.toNat at hi
    omega
  · exact (by decide : ¬('_'.toNat ≤ 57)) upper

end ViveProofs.Grammar.Lexer
