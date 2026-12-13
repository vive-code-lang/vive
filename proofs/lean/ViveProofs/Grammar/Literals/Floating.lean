-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Numerals

/-! The decimal components of S-LEX-001 floating-point spellings. -/
namespace ViveProofs.Grammar.Lexical

private def digitTail : List Char → List Char
  | '_' :: d :: ds => if d.isDigit then digitTail ds else '_' :: d :: ds
  | d :: ds => if d.isDigit then digitTail ds else d :: ds
  | [] => []

/-- Decimal digit runs allow a separator between successive digits,
    including in the fraction and exponent. -/
private def digits : List Char → Option (List Char)
  | [] => none
  | d :: ds => if d.isDigit then some (digitTail ds) else none

private def exponent : List Char → Bool
  | 'e' :: cs | 'E' :: cs =>
    let rest := match cs with
      | '+' :: ds | '-' :: ds => ds
      | _ => cs
    digits rest == some []
  | _ => false

/-- A fractional part and/or exponent follows a nonempty integer part. -/
def floating (text : String) : Bool :=
  match digits text.toList with
  | some ('.' :: rest) =>
    match digits rest with
    | some cs => cs.isEmpty || exponent cs
    | none => false
  | some cs => exponent cs
  | none => false

open Lexer (DigitTail Digits Digit)

/-- The exponent's optional sign is followed by decimal digits. -/
inductive SignedDigits : List Char → Prop
  | plain (digits : Digits none xs) : SignedDigits xs
  | signed (sign : c = '+' ∨ c = '-') (digits : Digits none xs) : SignedDigits (c :: xs)

def Exponent (xs : List Char) := ∃ c ds, xs = c :: ds ∧ (c = 'e' ∨ c = 'E') ∧ SignedDigits ds

/-- The integer part is followed by an exponent, or by a point with
    nonempty fractional digits and an optional exponent. -/
inductive FloatTail : List Char → Prop
  | power (exp : Exponent xs) : FloatTail xs
  | point (digits : Digits none ds) (end_ : rest = [] ∨ Exponent rest) : FloatTail ('.' :: (ds ++ rest))

def Floating (text : String) := ∃ ds tail, text.toList = ds ++ tail ∧ Digits none ds ∧ FloatTail tail

private theorem decimal (d : Char) : d.isDigit ↔ Digit none d := by
  simp [Char.isDigit, Digit]
  rfl

private theorem prefixTail (xs : List Char) : ∃ ds, xs = ds ++ digitTail xs ∧ DigitTail none ds := by
  fun_induction digitTail xs with
  | case1 d ds h ih =>
    obtain ⟨tail,split,ok⟩ := ih
    exact ⟨'_' :: d :: tail, by rw [digitTail, if_pos h]; exact congrArg ('_' :: d :: ·) split,
      .separated ((decimal d).mp h) ok⟩
  | case2 d ds h =>
    exact ⟨[],by rw [digitTail, if_neg h]; rfl,.nil⟩
  | case3 d ds ordinary h ih =>
    obtain ⟨tail,split,ok⟩ := ih
    exact ⟨d :: tail, by rw [digitTail.eq_2 _ _ ordinary, if_pos h]; exact congrArg (d :: ·) split,
      .digit ((decimal d).mp h) ok⟩
  | case4 d ds ordinary h =>
    exact ⟨[],by rw [digitTail.eq_2 _ _ ordinary, if_neg h]; rfl,.nil⟩
  | case5 => exact ⟨[],rfl,.nil⟩

private theorem prefixDigits (read : digits xs = some rest) : ∃ ds, xs = ds ++ rest ∧ Digits none ds := by
  cases xs with
  | nil => contradiction
  | cons c cs =>
    simp only [digits] at read
    split at read
    · rename_i digit
      cases Option.some.inj read
      obtain ⟨tail,eq,ok⟩ := prefixTail cs
      exact ⟨c :: tail,congrArg (c :: ·) eq, (decimal c).mp digit,ok⟩
    · contradiction

private def Boundary : List Char → Prop
  | [] => True
  | c :: _ => c = '.' ∨ c = 'e' ∨ c = 'E'

private theorem Boundary.stop (b : Boundary xs) : digitTail xs = xs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    rcases b with rfl | rfl | rfl <;> simp [digitTail, Char.isDigit]

private theorem tail_read (h : DigitTail none ds) (f : Boundary rest) : digitTail (ds ++ rest) = rest := by
  induction h with
  | nil => exact f.stop
  | digit d _ ih =>
    have diff : _ ≠ '_' := fun eq => (by decide : ¬Digit none '_') (eq ▸ d)
    rw [List.cons_append, digitTail.eq_2 _ _ (fun _ _ mark _ => diff mark), if_pos ((decimal _).mpr d), ih]
  | separated d _ ih =>
    rw [List.cons_append,List.cons_append,digitTail,if_pos ((decimal _).mpr d),ih]

private theorem digits_read (h : Digits none ds) (f : Boundary rest) : digits (ds ++ rest) = some rest := by
  cases ds with
  | nil => contradiction
  | cons c cs => rw [List.cons_append, digits, if_pos ((decimal _).mpr h.1), tail_read h.2 f]

private theorem allDigits : digits xs = some [] ↔ Digits none xs := by
  constructor
  · intro read
    obtain ⟨_,eq,h⟩ := prefixDigits read
    simpa [eq] using h
  · intro valid
    simpa using digits_read valid (rest := []) True.intro

private theorem signed_iff (xs : List Char) :
    Digits none (match xs with | '+' :: ds | '-' :: ds => ds | _ => xs) ↔ SignedDigits xs := by
  constructor
  · split
    · exact .signed (.inl rfl)
    · exact .signed (.inr rfl)
    · exact .plain
  · intro h
    cases h with
    | signed sign digits => rcases sign with rfl | rfl <;> exact digits
    | plain ds =>
      split
      · exact ((by decide : ¬Digit none '+') ds.1).elim
      · exact ((by decide : ¬Digit none '-') ds.1).elim
      · exact ds

private theorem exponent_iff : exponent xs ↔ Exponent xs := by
  constructor
  · unfold exponent
    split
    · intro h
      exact ⟨_,_,rfl,.inl rfl,(signed_iff _).mp (allDigits.mp (beq_iff_eq.mp h))⟩
    · intro h
      exact ⟨_,_,rfl,.inr rfl,(signed_iff _).mp (allDigits.mp (beq_iff_eq.mp h))⟩
    · intro h; contradiction
  · rintro ⟨_,_,rfl,(rfl | rfl),sign⟩ <;>
      exact beq_iff_eq.mpr (allDigits.mpr ((signed_iff _).mpr sign))

private theorem Exponent.boundary (h : Exponent xs) : Boundary xs := by
  obtain ⟨_,_,rfl,mark,_⟩ := h
  exact .inr mark

private theorem FloatTail.boundary (h : FloatTail xs) : Boundary xs := by
  cases h with
  | power e => exact e.boundary
  | point _ _ => exact .inl rfl

theorem floating_iff (text : String) : floating text ↔ Floating text := by
  unfold floating
  constructor
  · intro h
    split at h
    · rename_i tail read
      obtain ⟨_,eq,ds⟩ := prefixDigits read
      split at h
      · rename_i after frac
        obtain ⟨_,rfl,more⟩ := prefixDigits frac
        simp only [Bool.or_eq_true, List.isEmpty_iff, exponent_iff] at h
        exact ⟨_,_,eq,ds,.point more h⟩
      · contradiction
    · rename_i rest notPoint read
      obtain ⟨_,eq,ds⟩ := prefixDigits read
      exact ⟨_,_,eq,ds,.power (exponent_iff.mp h)⟩
    · contradiction
  · rintro ⟨_,_,eq,d,more⟩
    rw [eq, digits_read d more.boundary]
    cases more with
    | power e =>
      have h := exponent_iff.mpr e
      rcases e with ⟨_,_,rfl,(rfl | rfl),_⟩ <;> exact h
    | point frac exp =>
      have ok := exp.elim (fun e => e.symm ▸ (show Boundary [] from True.intro)) Exponent.boundary
      simpa [digits_read frac ok, exponent_iff] using exp

private theorem tail_digits (h : DigitTail none xs) : ∀ c ∈ xs, Digit none c ∨ c = '_' := by
  induction h with
  | nil => simp
  | digit d _ ih => exact List.forall_mem_cons.mpr ⟨.inl d,ih⟩
  | separated d _ ih => exact List.forall_mem_cons.mpr ⟨.inr rfl,List.forall_mem_cons.mpr ⟨.inl d,ih⟩⟩

theorem decimal_chars (h : Digits none xs) : ∀ c ∈ xs, Digit none c ∨ c = '_' := by
  cases xs with
  | nil => contradiction
  | cons _ _ => exact List.forall_mem_cons.mpr ⟨.inl h.1,tail_digits h.2⟩

def FloatChar (c : Char) := Digit none c ∨ c ∈ ['_', '.', 'e', 'E', '+', '-']

private theorem component (h : Digits none xs) : ∀ c ∈ xs, FloatChar c := by
  intro c m
  rcases decimal_chars h c m with d | rfl
  · exact .inl d
  · exact .inr (by simp)

private theorem Exponent.chars (h : Exponent xs) : ∀ c ∈ xs, FloatChar c := by
  obtain ⟨_,_,rfl,mark,sig⟩ := h
  rw [List.forall_mem_cons]
  refine ⟨.inr (by rcases mark with rfl | rfl <;> simp), ?_⟩
  cases sig with
  | plain d => exact component d
  | signed sign d => exact List.forall_mem_cons.mpr ⟨.inr (by rcases sign with rfl | rfl <;> simp),component d⟩

theorem Floating.alphabet (h : Floating text) : ∀ c ∈ text.toList, FloatChar c := by
  obtain ⟨_,_,eq,d,end_⟩ := h
  rw [eq, List.forall_mem_append]
  refine ⟨component d,?_⟩
  cases end_ with
  | power e => exact e.chars
  | point d extra =>
    rw [List.forall_mem_cons, List.forall_mem_append]
    refine ⟨.inr (by simp),component d,?_⟩
    rcases extra with rfl | e
    · simp
    · exact e.chars

theorem Floating.initial (h : Floating text) : ∃ c cs, text.toList = c :: cs ∧ Digit none c := by
  obtain ⟨ds,_,eq,d,_⟩ := h
  cases ds with
  | nil => contradiction
  | cons _ _ => exact ⟨_,_,eq,d.1⟩

theorem Floating.mark (h : Floating text) : ∃ c ∈ text.toList, c = '.' ∨ c = 'e' ∨ c = 'E' := by
  obtain ⟨_,_,eq,_,end_⟩ := h
  rw [eq]
  cases end_ with
  | power p =>
    obtain ⟨c,_,rfl,ok,_⟩ := p
    exact ⟨c,List.mem_append.mpr (.inr (by simp)),.inr ok⟩
  | point => exact ⟨'.',List.mem_append.mpr (.inr (by simp)),.inl rfl⟩

theorem Floating.not_numeral (h : Floating text) : ¬Lexer.Numeral text.toList := by
  intro num
  obtain ⟨c,mem,mark⟩ := h.mark
  have all := h.alphabet
  generalize text.toList = xs at num mem all
  cases num with
  | decimal d =>
    have ok := decimal_chars d _ mem
    rcases mark with rfl | rfl | rfl <;> simp [Digit] at ok
  | prefixed p _ =>
    have ok := all (Lexer.marker p) (by simp)
    cases p <;> simp [Lexer.marker, FloatChar, Digit] at ok

end ViveProofs.Grammar.Lexical
