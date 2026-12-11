-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Span
import ViveProofs.Wire.Decimal
import ViveProofs.Text.Natural

/-! The C profile accepts exactly the canonical unsigned decimal
    numerals, with their mathematical values. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Wire (Numeral)

private theorem digit (d : Nat) (h : d < 10) : d.digitChar.toNat = 48+d :=
  (by decide : ∀ i : Fin 10, i.val.digitChar.toNat = 48+i.val) ⟨d,h⟩

private theorem char_value {c : Char} (h : c.isDigit) : ∃ d < 10, d.digitChar = c := by
  have hh := (digit_iff c).mp h
  have bound : c.toNat - 48 < 10 := by omega
  refine ⟨_,bound,Char.ext (UInt32.toNat_inj.mp ?_)⟩
  change (c.toNat-48).digitChar.toNat = c.toNat
  rw [digit _ bound]
  omega

private theorem leading (valid : Numeral n digits) (eq : digits = '0' :: rest) : n = 0 ∧ rest = [] := by
  induction valid generalizing rest with
  | one d =>
    have parts := List.cons.inj eq
    have h := digit _ d
    rw [parts.1] at h
    change 48 = 48+_ at h
    exact ⟨by omega,parts.2.symm⟩
  | @more n cs d prefix_ positive hd ih =>
    cases cs with
    | nil => exact (prefix_.nonempty rfl).elim
    | cons c cs =>
      have head := (List.cons.inj eq).1
      have zero := (ih (rest := cs) (by rw [head])).1
      omega

private theorem extended (more : List Char) (valid : Numeral n front) (pos : n > 0)
    (digits : ∀ c ∈ more, c.isDigit) : ∃ m, Numeral m (front ++ more) := by
  induction more generalizing n front with
  | nil => simpa using (show ∃ m, Numeral m front from ⟨_,valid⟩)
  | cons c cs ih =>
    have h := List.forall_mem_cons.mp digits
    obtain ⟨d,bound,rfl⟩ := char_value h.1
    simpa using ih (valid.more pos bound) (by omega) h.2

private theorem canonical (notZero : ∀ c rest, cs ≠ '0'::c::rest) (present : cs ≠ [])
    (digits : ∀ c ∈ cs, c.isDigit) : ∃ n, Numeral n cs := by
  cases cs with
  | nil => contradiction
  | cons c cs =>
    obtain ⟨a,tail⟩ := List.forall_mem_cons.mp digits
    obtain ⟨d,bound,rfl⟩ := char_value a
    by_cases zero : d = 0
    · subst d
      cases cs with
      | nil => exact ⟨_,.one bound⟩
      | cons a rest => exact (notZero a rest rfl).elim
    · exact extended cs (.one bound) (by omega) tail

private theorem digits (cs : List Char) (start : Nat) :
    cs.foldlM decimal.digit start = some n ↔
      (∀ c ∈ cs, c.isDigit) ∧ cs.foldl Text.decimalStep start = n := by
  induction cs generalizing start with
  | nil => simp
  | cons c cs ih =>
    cases h : c.isDigit <;> simp [List.foldlM_cons,decimal.digit,h,ih,Text.decimalStep]

private theorem value (h : Numeral n cs) : cs.foldl Text.decimalStep 0 = n :=
  ((Text.toNat_iff (String.mk cs)).mp h.parse).value

theorem decimal_iff : decimal cs = some n ↔ Numeral n cs := by
  unfold decimal
  split
  · exact ⟨by intro h; contradiction,fun valid => (valid.nonempty rfl).elim⟩
  · exact ⟨by intro h; contradiction,fun valid => by have := (leading valid rfl).2; contradiction⟩
  · rename_i present notZero
    rw [digits]
    constructor
    · rintro ⟨ds,total⟩
      obtain ⟨m,valid⟩ := canonical notZero present ds
      rw [value valid] at total
      exact total ▸ valid
    · exact fun h => ⟨h.digits,value h⟩

inductive Ending (n : Nat) : List Char → Token → List Char → Prop
  | plain (last : NumberEnd tail) : Ending n tail (.number n) tail
  | unsignedSmall (last : NumberEnd tail) : Ending n ('u'::tail) (.unsignedInt n) tail
  | unsignedCapital (last : NumberEnd tail) : Ending n ('U'::tail) (.unsignedInt n) tail
  | unsignedLong (last : NumberEnd tail) : Ending n ('U'::'L'::tail) (.unsigned n) tail
  | unsignedLongLong (last : NumberEnd tail) : Ending n ('U'::'L'::'L'::tail) (.unsigned n) tail

private theorem test : (!cs.head?.any (fun c => continuesName c || c == '.')) = true ↔ NumberEnd cs := by
  cases cs <;> simp [NumberEnd]

theorem finish_iff : finish n cs = some (token,rest) ↔ Ending n cs token rest := by
  constructor
  · intro h
    unfold finish at h
    dsimp only at h
    split at h
    all_goals
      split at h <;> try contradiction
      cases Option.some.inj h
      constructor <;> exact test.mp (by assumption)
  · intro h
    cases h with
    | plain e =>
      have ne : cs.head? ≠ some 'U' := fun has => by have := e 'U' has; contradiction
      have lo : cs.head? ≠ some 'u' := fun has => by have := e 'u' has; contradiction
      unfold finish
      dsimp only
      split <;> first | exact (ne rfl).elim | exact (lo rfl).elim | exact if_pos (test.mpr e)
    | unsignedSmall e => exact if_pos (test.mpr e)
    | unsignedCapital e =>
      have ne : ∀ xs, rest ≠ 'L'::xs := by rintro xs rfl; have := e 'L' rfl; contradiction
      rw [finish.eq_4 n rest (fun _ => ne _) ne]
      exact if_pos (test.mpr e)
    | unsignedLong e =>
      have ne : ∀ xs, rest ≠ 'L'::xs := by rintro xs rfl; have := e 'L' rfl; contradiction
      rw [finish.eq_2 n rest ne]
      exact if_pos (test.mpr e)
    | unsignedLongLong e =>
      exact if_pos (test.mpr e)

theorem Ending.end_digits (h : Ending n more token tail) : Stops Char.isDigit more := by
  cases h with
  | plain last => exact last.digit
  | unsignedSmall | unsignedCapital | unsignedLong | unsignedLongLong => rw [stops_cons]; decide

theorem Ending.length (h : Ending n more token tail) : tail.length ≤ more.length := by
  cases h <;> simp <;> omega

end ViveProofs.Renderer.Lexer
