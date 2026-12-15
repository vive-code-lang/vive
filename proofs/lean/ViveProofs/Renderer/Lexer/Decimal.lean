-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Span
import ViveProofs.Wire.Decimal

/-! The C profile accepts exactly the canonical unsigned decimal
    numerals, with their mathematical values. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Wire (Numeral)

private theorem digit (d : Nat) (h : d < 10) : d.digitChar.toNat = d+48 :=
  (by decide : ∀ i : Fin 10, i.val.digitChar.toNat = i.val+48) ⟨d,h⟩

private theorem char_value {c : Char} (h : c.isDigit) : ∃ d < 10, d.digitChar = c := by
  have hh := (digit_iff c).mp h
  have bound : c.toNat - 48 < 10 := by omega
  refine ⟨_,bound,Char.ext (UInt32.toNat_inj.mp ?_)⟩
  change (c.toNat-48).digitChar.toNat = c.toNat
  rw [digit _ bound]
  omega

private theorem read (start : Numeral n first)
    (ok : takeDigits ending n cs = some result) :
    ∃ m ds tail, Numeral m ds ∧ first ++ cs = ds ++ tail ∧ ending m tail = some result := by
  induction cs generalizing n first with
  | nil => exact ⟨_,_,[],start,rfl,ok⟩
  | cons c cs ih =>
    rw [takeDigits] at ok
    split at ok
    · rename_i h
      split at ok
      · contradiction
      · obtain ⟨d,hd,rfl⟩ := char_value h
        simp [digit d hd] at ok
        simpa using ih (start.more (by omega) hd) ok
    · exact ⟨_,_,_,start,rfl,ok⟩

theorem takeDigits_sound (h : c.isDigit) (ok : takeDigits ending (c.toNat - '0'.toNat) cs = some result) :
    ∃ m ds tail, Numeral m ds ∧ c :: cs = ds ++ tail ∧ ending m tail = some result := by
  obtain ⟨d,hd,rfl⟩ := char_value h
  simp [digit d hd] at ok
  exact read (.one hd) ok

/-- Reading a canonical prefix leaves its value and the entire remaining input. -/
private theorem continued (valid : Numeral n ds) (front : ds = x :: xs) (tail : List Char) :
    takeDigits ending (x.toNat - '0'.toNat) (xs ++ tail) = takeDigits ending n tail := by
  induction valid generalizing xs tail with
  | one hd => cases front; simp [digit _ hd]
  | @more n ds d pre pos hd ih =>
    cases ds with
    | nil => exact (pre.nonempty rfl).elim
    | cons a as_ =>
      cases front
      have dig := (Numeral.one hd).digits _ (List.mem_singleton.mpr rfl)
      simpa [takeDigits,digit d hd,dig,Nat.ne_of_gt pos] using ih rfl (d.digitChar :: tail)

theorem takeDigits_complete (valid : Numeral n (x :: xs)) (stop : Stops Char.isDigit tail) :
    takeDigits ending (x.toNat - '0'.toNat) (xs ++ tail) = ending n tail := by
  rw [continued valid rfl]
  cases tail <;> simp_all [takeDigits]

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
