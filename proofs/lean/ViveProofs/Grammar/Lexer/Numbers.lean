-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Decimal

/-! Maximal numeric tokens. Each nonempty decimal extension begins
    with a marker excluded from the preceding component's alphabet. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text Vive.Surface.Lexer
open Lexical (Exponent Floating)

private theorem shorter (eq : xs ++ rest = ys ++ (c : Char) :: tail) (no : c ∉ xs) : xs.length ≤ ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x xs => exact (no (List.mem_cons.mpr (.inl (List.cons.inj eq).1.symm))).elim
  | cons y ys ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs => exact Nat.succ_le_succ (ih (List.cons.inj eq).2 (fun h => no (List.mem_cons_of_mem _ h)))

private theorem join (left : Longest f src xs rem) (right : Longest g rem ys after)
    (separated : ∀ c tail, g (c :: tail) → c ∉ xs) :
    Longest (Sequence f g) src (xs ++ ys) after := by
  refine ⟨by rw [left.split,right.split,List.append_assoc],⟨_,_,rfl,left.valid,right.valid⟩,?_⟩
  rintro _ more eq ⟨a,b,rfl,d,e⟩
  rw [List.append_assoc] at eq
  have le := left.longest a _ eq d
  simp only [List.length_append]
  cases b with
  | nil => simpa using Nat.le_trans le (Nat.le_add_right ..)
  | cons c tail =>
    have same := left.split.symm.trans eq
    have ge := shorter same (separated _ _ e)
    obtain ⟨rfl,r⟩ := List.append_inj same (Nat.le_antisymm ge le)
    exact Nat.add_le_add_left (right.longest _ _ r e) _

private def Fixed := Sequence (Digits false) (Optional Fraction)
private def Full := Sequence Fixed (Optional Exponent)

private theorem digits_avoid (d : Digits false xs) (bad : c = '.' ∨ c = 'e' ∨ c = 'E') : c ∉ xs := by
  intro mem
  have := Lexical.decimal_chars d _ mem
  rcases bad with rfl | rfl | rfl <;> simp [Digit] at this

private theorem fixed_avoid (f : Fixed xs) (bad : c = 'e' ∨ c = 'E') : c ∉ xs := by
  obtain ⟨_,_,rfl,ds,frac⟩ := f
  rw [List.mem_append, not_or]
  refine ⟨digits_avoid ds (.inr bad),?_⟩
  rcases frac with rfl | ⟨ds,rfl,d⟩
  · simp
  · rw [List.mem_cons,not_or]
    exact ⟨by rcases bad with rfl | rfl <;> decide,digits_avoid d (.inr bad)⟩

private theorem full_iff : Full xs ↔ Digits false xs ∨ Floating (String.mk xs) := by
  constructor
  · rintro ⟨_,exp,rfl,⟨ds,_,rfl,d,frac⟩,power⟩
    rcases frac with rfl | ⟨after,rfl,f⟩
    · rw [List.append_nil]
      rcases power with rfl | e
      · simpa using Or.inl d
      · exact .inr ⟨_,_,rfl,d,.power e⟩
    · rw [List.append_assoc]
      exact .inr ⟨_,_,rfl,d,.point f power⟩
  · rintro (d | ⟨ds,rest,eq,d,tail⟩)
    · exact ⟨xs,[],by simp,⟨xs,[],by simp,d,.inl rfl⟩,.inl rfl⟩
    · change xs = ds ++ rest at eq
      subst xs
      cases tail with
      | power e => exact ⟨ds,_,rfl,⟨ds,[],by simp,d,.inl rfl⟩,.inr e⟩
      | @point frac exp f e =>
        exact ⟨ds ++ '.' :: frac,exp,by simp [List.append_assoc],⟨_,_,rfl,d,.inr ⟨_,rfl,f⟩⟩,e⟩

private theorem full_finish (i : Offset pos) (h : Suffix s pos src) (first : Finish (Digits false) src pos i.val) :
    Finish Full src pos (decimalEnd s i).val := by
  obtain ⟨ds,rem,whole,e⟩ := first
  have suf : Suffix s i.val rem := by rw [e]; exact (whole.split ▸ h).advance
  obtain ⟨frac,rs,f,e'⟩ := fraction_finish i suf
  have fixed : Longest Fixed src (ds ++ frac) rs := by
    apply join whole f
    rintro c _ (nil | ⟨_,eq,_⟩)
    · contradiction
    · exact digits_avoid whole.valid (.inl (List.cons.inj eq).1)
  have rs_ : Suffix s (fractionEnd s i).val rs := by rw [e']; exact (f.split ▸ suf).advance
  obtain ⟨exp,tail,p,e''⟩ := exponent_finish _ rs_
  refine ⟨(ds++frac)++exp,tail,join fixed p ?_,?_⟩
  · rintro c _ (nil | ⟨_,_,eq,mark,_⟩)
    · contradiction
    · cases (List.cons.inj eq).1
      exact fixed_avoid fixed.valid mark
  · rw [decimalEnd_eq,e'',e',e,width_append,width_append]; omega

private theorem from_decimal (h : Longest Full src w tail) (no : ¬HexHead src) :
    Longest Numeric src w tail := by
  refine ⟨h.split, (full_iff.mp h.valid).elim (fun x => .integer (.decimal x)) .float,?_⟩
  intro xs rest eq v
  apply h.longest _ _ eq
  apply full_iff.mpr
  cases v with
  | integer n => exact .inl (n.without_hex (eq ▸ no))
  | float f => exact .inr f

private theorem from_hex (h : Longest Numeral ('0' :: 'x' :: src) ('0' :: 'x' :: w) tail) :
    Longest Numeric ('0' :: 'x' :: src) ('0' :: 'x' :: w) tail := by
  refine ⟨h.split, .integer h.valid,?_⟩
  intro xs rest eq v
  cases v with
  | integer n => exact h.longest _ _ eq n
  | float f =>
    have no : 'x' ∉ xs := by
      intro m
      have := f.alphabet 'x' m
      simp [Lexical.FloatChar,Digit] at this
    have short := shorter (ys := ['0']) eq.symm no
    simp only [List.length_cons,List.length_nil] at *
    omega

/-- Both profiles consume the longest complete integer or decimal token. -/
theorem numeric_longest (h : Suffix s pos (c :: cs)) (first : Digit false c) :
    Recognized Numeric (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  rw [h.getByte, word]
  dsimp only
  rw [if_neg (digit_not_letter first), if_pos ((lead_digit _).mpr first)]
  cases flag : (lead c == ascii '0' && byteAt s (Offset.first pos).val == ascii 'x' &&
    hexDigit (byteAt s ((Offset.first pos).val+1))) with
  | false =>
    have notHex : ¬HexHead (c :: cs) := fun d => by
      have yes := (hex_head h).mpr d
      change (lead c == ascii '0' && byteAt s (pos+1) == ascii 'x' && hexDigit (byteAt s (pos+2))) = false at flag
      rw [flag] at yes
      contradiction
    let i := numberEnd s false (Offset.first pos)
    have init : Finish (Digits false) (c :: cs) pos i.val := by
      obtain ⟨w,tail,best,bound⟩ := numberEnd_longest (hex := false) (Offset.first pos) (h.forward first.ascii)
      refine ⟨c::w,tail,best.prepend ⟨first,best.valid⟩ (fun _ _ _ v => v.2),?_⟩
      rw [show i.val = _ from bound,width_cons,first.ascii.size,←Nat.add_assoc]
      rfl
    obtain ⟨_,_,best,bound⟩ := full_finish i h init
    exact (from_decimal best notHex).recognized h bound
  | true =>
    obtain ⟨d, ds, split, digit⟩ := (hex_head h).mp flag
    obtain ⟨rfl, rfl⟩ := List.cons.inj split
    have hx := h.forward (by decide)
    obtain ⟨w, tail, best, bound⟩ := digits_longest ((Offset.first pos).add 1) (hx.forward (by decide)) digit
    have longest : Longest Numeral ('0' :: 'x' :: d :: ds) ('0' :: 'x' :: w) tail :=
      best.prependTwo (.hex best.valid) (fun _ v => v.with_hex)
    apply (from_hex longest).recognized h
    simp only [↓reduceIte, bound, width_cons]
    change pos + 2 + width w = pos + (1 + (1 + width w))
    omega

theorem integer_longest (h : Suffix s pos (c :: cs)) (first : Digit false c)
    (int : ¬Floating (word s mode pos (s.getUtf8Byte pos h.inside)).2) :
    Recognized Numeral (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  obtain ⟨w,rest,best,stop,spelled⟩ := numeric_longest (mode := mode) h first
  rw [spelled] at int
  cases best.valid with
  | float f => exact (int f).elim
  | integer n => exact ⟨w,rest,⟨best.split,n,fun xs tail eq d => best.longest xs tail eq (.integer d)⟩,stop,spelled⟩

end ViveProofs.Grammar.Lexer
