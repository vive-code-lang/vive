-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Word
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.Grammar.Lexer.Decoding

/-! A flat table accepts every physical word numeral and every Surface
integer that fits. The overlapping spellings have the same value. -/
namespace ViveProofs.CoreSyntax.Physical
open Grammar.Lexical (Integer DigitAt)
open Grammar.Lexer (Ascii)
open Text (Suffix)

private theorem nibble_at (h : Suffix raw i (c::cs)) (d : Grammar.ByteLiterals.Nibble c a) :
    Ascii c ∧ DigitAt raw (some .hex) i a := by
  unfold Grammar.ByteLiterals.Nibble at d
  have small : Ascii c := by unfold Ascii; omega
  refine ⟨small,h.inside,?_⟩
  rw [h.getByte,small.lead]
  rcases d with ⟨lo,hi,rfl⟩ | ⟨lo,hi,rfl⟩ | ⟨lo,hi,rfl⟩ <;>
    simp (disch := omega) [Grammar.Lexical.digitValue,small.value,if_pos,if_neg]

private theorem hex_digits (h : Suffix raw i cs) (ne : cs ≠ []) (digits : Accumulate v cs n) :
    Grammar.Lexical.Digits raw (some .hex) i v n := by
  induction digits generalizing i with
  | done => contradiction
  | @digit c a v tail value d more ih =>
    obtain ⟨small,bit⟩ := nibble_at h d
    have next := h.forward small
    cases tail with
    | nil =>
      cases more
      simpa [Grammar.Lexical.radix,Nat.mul_comm] using (Grammar.Lexical.Digits.last (n:=v) bit next.empty)
    | cons x xs =>
      refine .more bit ?_
      simpa [Grammar.Lexical.radix,Nat.mul_comm] using (ih next (by simp))

theorem Numeral.integer (h : Numeral s n) (lo : ¬s.startsWith "0X") : Integer s n := by
  rcases h with dec | ⟨⟨tail,eq | eq⟩,ne,ds⟩
  · exact dec.integer
  · have start : Suffix s 0 ('0'::'x'::tail) := eq ▸ Suffix.start s
    rw [Integer, if_pos ((Text.startsWith_iff ..).mpr ⟨_,eq⟩)]
    rw [eq] at ne ds
    exact hex_digits ((start.forward (by decide)).forward (by decide)) ne ds
  · exact (lo ((Text.startsWith_iff ..).mpr ⟨_,eq⟩)).elim

private theorem integer_lower (h : Integer raw n) : ¬raw.startsWith "0X" := by
  intro cap
  obtain ⟨tail,eq⟩ := (Text.startsWith_iff ..).mp cap
  change raw.toList = '0' :: 'X' :: tail at eq
  have num := (Grammar.Lexer.numeral_iff raw).mpr ⟨n,h⟩
  generalize raw.toList = xs at num eq
  cases num with
  | prefixed p _ => cases p <;> simp [Grammar.Lexer.marker] at eq
  | decimal ds =>
    subst xs
    cases ds.2 with
    | digit d _ => exact (by decide : ¬Grammar.Lexer.Digit none 'X') d

private theorem integer_first (h : Integer raw n) : raw.front.isDigit := by
  have num := (Grammar.Lexer.numeral_iff raw).mpr ⟨n,h⟩
  cases eq : raw.toList with
  | nil => rw [eq] at num; cases num; contradiction
  | cons c cs =>
    have head : raw.front = c := (eq ▸ Suffix.start raw).char
    rw [eq] at num
    simpa [head,Grammar.Lexer.Digit,Char.isDigit] using num.first

open Vive.Core (readWord? wordLiteral? hexPrefix)
open Vive.Source (tableWord?)

private theorem wordRead (w : UInt64) (s : String) (f : String → Option Nat) :
    readWord? s f = .ok (some w) ↔ s.front.isDigit ∧ f s = some w.toNat := by
  cases digit : s.front.isDigit
  · simp [readWord?,digit,pure,Except.pure]
  cases r : f s with
  | none => cases h : hexPrefix s <;> simp [readWord?,digit,r,h,pure,Except.pure,bind,Except.bind,throw]
  | some n =>
    by_cases fits : n < 2^64
    · simp [readWord?,digit,r,fits,pure,Except.pure,bind,Except.bind,throw]
      constructor
      · intro equ
        simpa [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits] using congrArg UInt64.toNat equ
      · intro equ; simp [equ]
    · have no : n ≠ w.toNat := fun eq => fits (eq ▸ w.toNat_lt)
      simp [readWord?,digit,r,fits,pure,Except.pure,bind,Except.bind,throw,no]

def TableNumeral (s : String) (n : Nat) := Numeral s n ∨ Integer s n

theorem tableWord_iff : tableWord? s = .ok (some w) ↔ TableNumeral s w.toNat := by
  have cap : (s.front == '0' && s.get ⟨1⟩ == 'X') ↔ s.startsWith "0X" := by
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,Text.startsWith_iff]
    exact Text.leading_pair (a:='0') (b:='X') (by decide) (by decide)
  by_cases upper : s.startsWith "0X"
  · obtain ⟨cs,eq⟩ := (Text.startsWith_iff ..).mp upper
    have pre : HexPrefix s := ⟨cs,.inr eq⟩
    have same : tableWord? s = wordLiteral? s := by
      simp [tableWord?,wordLiteral?,readWord?,cap.mpr upper,prefix_iff.mpr pre]
    rw [same,word_iff]
    exact ⟨.inl,fun x => x.elim id fun i => (integer_lower i upper).elim⟩
  unfold tableWord?
  rw [wordRead]
  simp only [if_neg (mt cap.mp upper),Integer.value_iff]
  refine ⟨fun p => .inr p.2,fun d => ?_⟩
  have h := d.elim (fun old => old.integer upper) id
  exact ⟨integer_first h,h⟩
end ViveProofs.CoreSyntax.Physical
