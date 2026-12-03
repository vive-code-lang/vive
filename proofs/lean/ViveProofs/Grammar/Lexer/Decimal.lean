-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Literals.Floating
import ViveProofs.Grammar.Lexer.Spans

/-! Physical decimal tokens extend an integer digit run with an optional
    fraction and an optional signed exponent. Each component requires
    at least one digit. A partial suffix remains for the next token. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text Vive.Surface.Lexer
open Lexical (SignedDigits Exponent)

inductive Numeric (mixed : Bool) : Spelling
  | integer (h : Numeral xs) : Numeric mixed xs
  | float (enabled : mixed = true) (h : Lexical.Floating (String.mk xs)) : Numeric mixed xs

theorem Numeral.first (h : Numeral (c :: cs)) : Digit false c := by
  cases h with
  | decimal d => exact d.1
  | hex _ => decide

theorem Numeric.first (h : Numeric mode (c :: cs)) : Digit false c := by
  cases h with
  | integer n => exact n.first
  | float _ f =>
    obtain ⟨_,_,eq,d⟩ := f.initial
    cases (List.cons.inj eq).1
    exact d

theorem Numeric.not_nil : ¬Numeric mode [] := by
  intro h
  cases h with
  | integer n => cases n; contradiction
  | float _ f => obtain ⟨_,_,eq,_⟩ := f.initial; cases eq

theorem Numeric.plain (h : Numeric mode xs) : Run Plain xs := by
  cases h with
  | integer n => exact n.plain
  | float _ f =>
    intro c m
    rcases f.alphabet c m with d | mark
    · exact d.plain
    · exact (by decide : ∀ c ∈ ['_', '.', 'e', 'E', '+', '-'], Plain c) _ mark

def Fraction (xs : List Char) := ∃ ds, xs = '.' :: ds ∧ Digits false ds

def Optional (form : Spelling) (xs : List Char) := xs = [] ∨ form xs

def Sequence (f g : Spelling) (xs : List Char) := ∃ a b, xs = a ++ b ∧ f a ∧ g b

def Finish (form : Spelling) (src : List Char) (start stop : Nat) :=
  ∃ xs rest, Longest form src xs rest ∧ stop = start + width xs

private theorem Finish.absent (h : Missing form src) : Finish (Optional form) src start start := by
  refine ⟨[],src,⟨rfl,.inl rfl,?_⟩,by simp⟩
  intro w r eq v
  rcases v with rfl | hit
  · simp
  · exact (h _ _ eq hit).elim

private theorem test (h : Suffix s i xs) (c : Char) (ascii_ : Ascii c) (live : c.toNat ≠ 0) :
    (byteAt s i == ascii c) ↔ ∃ tail, xs = c :: tail := by
  rw [beq_iff_eq, h.head_eq ascii_ live]
  cases xs <;> simp

private theorem numeric (h : Suffix s i xs) :
    digit (byteAt s i) ↔ ∃ d tail, xs = d :: tail ∧ Digit false d := h.has_digit (hex := false)

private theorem prefixed (i : Offset start) (h : Suffix s i.val xs) (off : i.val = pos + width pre)
    (build : ∀ ds, Digits false ds → form (pre ++ ds))
    (peel : ∀ w r, pre ++ xs = w ++ r → form w → ∃ ds, w = pre ++ ds ∧ Digits false ds) :
    Finish (Optional form) (pre ++ xs) pos
      (if digit (byteAt s i.val) then (numberEnd s false (i.add 1)).val else pos) := by
  split
  · rename_i yes
    obtain ⟨d,tail,rfl,digit⟩ := (numeric h).mp yes
    obtain ⟨ns,rest,more,bound⟩ := numberEnd_longest (hex := false) (i.add 1) (h.forward digit.ascii)
    have best : Longest (Digits false) (d :: tail) (d :: ns) rest :=
      more.prepend ⟨digit,more.valid⟩ (fun _ _ _ v => v.2)
    refine ⟨pre ++ d :: ns,rest,⟨by rw [best.split,List.append_assoc],.inr (build _ best.valid),?_⟩,?_⟩
    · intro w r split v
      rcases v with rfl | v
      · exact Nat.zero_le _
      obtain ⟨cs,rfl,ds⟩ := peel _ _ split v
      rw [List.append_assoc] at split
      simp only [List.length_append]
      exact Nat.add_le_add_left (best.longest _ _ (List.append_cancel_left split) ds) _
    · rw [bound,width_append,width_cons,digit.ascii.size]
      simp only [Offset.add,off,Nat.add_assoc]
  · rename_i no
    apply Finish.absent
    intro w r split v
    obtain ⟨ds,rfl,valid⟩ := peel _ _ split v
    rw [List.append_assoc] at split
    cases ds with
    | nil => contradiction
    | cons d ds => exact no ((numeric h).mpr ⟨_,_,List.append_cancel_left split,valid.1⟩)

theorem fraction_finish (i : Offset start) (h : Suffix s i.val xs) :
    Finish (Optional Fraction) xs i.val (fractionEnd s i).val := by
  unfold fractionEnd withFraction
  by_cases dot : (byteAt s i.val == ascii '.')
  · obtain ⟨tail,rfl⟩ := (test h _ (by decide) (by decide)).mp dot
    have affix := prefixed (i.add 1) (h.forward (by decide)) (pre := ['.']) (pos := i.val) rfl
      (form := Fraction) (fun _ d => ⟨_,rfl,d⟩) (fun _ _ _ v => v)
    simp only [dot, Bool.true_and]
    split <;> simp_all [Offset.add]
  · have notDot := mt (test h _ (by decide) (by decide)).mpr dot
    rw [if_neg (fun e => dot (Bool.and_eq_true_iff.mp e).1)]
    exact Finish.absent (fun _ r eq ⟨ds,e,_⟩ => notDot ⟨ds++r,by rw [eq,e]; rfl⟩)

private theorem pairTest (h : Suffix s i xs) (a b : Char) (la : Ascii a ∧ a.toNat ≠ 0) (lb : Ascii b ∧ b.toNat ≠ 0) :
    (byteAt s i == ascii a || byteAt s i == ascii b) ↔ ∃ c rest, xs = c :: rest ∧ (c = a ∨ c = b) := by
  rw [Bool.or_eq_true, test h a la.1 la.2, test h b lb.1 lb.2]
  exact ⟨fun h => h.elim (fun ⟨r,e⟩ => ⟨_,r,e,.inl rfl⟩) (fun ⟨r,e⟩ => ⟨_,r,e,.inr rfl⟩),
    fun ⟨_,r,eq,mark⟩ => mark.elim (fun e => .inl ⟨r,e ▸ eq⟩) (fun e => .inr ⟨r,e ▸ eq⟩)⟩

private theorem posIf (p : Prop) [Decidable p] (a b : Offset start) :
    (if p then a else b).val = if p then a.val else b.val := by split <;> rfl

theorem exponent_finish (i : Offset start) (h : Suffix s i.val xs) :
    Finish (Optional Exponent) xs i.val (exponentEnd s i).val := by
  unfold exponentEnd
  dsimp only
  have classify := pairTest h 'e' 'E' (by decide) (by decide)
  split
  · rename_i mark
    obtain ⟨m,ys,rfl,hm⟩ := classify.mp mark
    have narrow : Ascii m := by rcases hm with rfl | rfl <;> decide
    have aft := h.forward narrow
    by_cases sign : (byteAt s (i.val + 1) == ascii '-' || byteAt s (i.val+1) == ascii '+')
    · obtain ⟨ch,tail,rfl,hc⟩ := (pairTest aft '-' '+' (by decide) (by decide)).mp sign
      have one : Ascii ch := by rcases hc with rfl | rfl <;> decide
      have no : ¬Digit false ch := by rcases hc with rfl | rfl <;> decide
      have take := prefixed (i.add 2) (aft.forward one) (pre := [m,ch]) (pos := i.val)
        (by simp [Offset.add,narrow.size,one.size])
        (form := Exponent) (fun _ d => ⟨m,_,rfl,hm,.signed hc.symm d⟩) (by
          rintro _ _ eq ⟨a,ds,rfl,_,ok⟩
          obtain ⟨rfl,sub⟩ := List.cons.inj eq
          cases ok with
          | signed _ d =>
            cases (List.cons.inj sub).1
            exact ⟨_,rfl,d⟩
          | plain d =>
            cases ds with
            | nil => contradiction
            | cons a ds => cases (List.cons.inj sub).1; exact (no d.1).elim)
      simp only [if_pos sign,posIf]
      exact take
    · have no := mt (pairTest aft '-' '+' (by decide) (by decide)).mpr sign
      have take := prefixed (i.add 1) aft (pre := [m]) (pos := i.val) (by simp [Offset.add,narrow.size])
        (form := Exponent) (fun _ d => ⟨m,_,rfl,hm,.plain d⟩) (by
          rintro _ _ eq ⟨a,ds,rfl,_,ok⟩
          obtain ⟨rfl,sub⟩ := List.cons.inj eq
          cases ok with
          | plain d => exact ⟨_,rfl,d⟩
          | signed sg _ => exact (no ⟨_,_,sub,sg.symm⟩).elim)
      simp only [if_neg sign,posIf]
      exact take
  · rename_i no
    apply Finish.absent
    rintro _ _ eq ⟨c,ds,rfl,hc,_⟩
    exact no (classify.mpr ⟨_,_,eq,hc⟩)

end ViveProofs.Grammar.Lexer
