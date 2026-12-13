-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer.ASCII

/-! Normalize the implementation's byte comparisons and ASCII case folding
    to mathematical digit values in the S-LEX-001 integer rule. -/

namespace ViveProofs.Grammar.Lexical

open Vive.Surface
open Lexer (RadixPrefix)

def radix : Option RadixPrefix → Nat
  | none => 10
  | some .hex => 16
  | some .binary => 2

/-- A binary numeral uses only 0 and 1. Hexadecimal includes ASCII
    letters A through F in either case, denoting 10 through 15. -/
def digitValue (pre : Option RadixPrefix) (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ (if pre = some .binary then 49 else 57) then some (n - 48)
  else if pre = some .hex ∧ 65 ≤ n ∧ n ≤ 70 then some (n - 65 + 10)
  else if pre = some .hex ∧ 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else none

theorem digitValue_separator (pre : Option RadixPrefix) (b : UInt8) (h : b.toNat = 95) :
    digitValue pre b = none := by
  rcases pre with _ | (_ | _) <;> simp [digitValue, h]

private def decoded (pre : Option RadixPrefix) (b : UInt8) : Option Nat :=
  if Lexer.numericDigit b pre then
    some (if b ≤ 57 then (b - 48).toNat else (b ||| 32).toNat - 97 + 10)
  else none

private theorem decoded_eq (pre : Option RadixPrefix) (b : UInt8) : decoded pre b = digitValue pre b := by
  have all : ∀ i : Fin 256, decoded pre (UInt8.ofFin i) = digitValue pre (UInt8.ofFin i) := by
    rcases pre with _ | (_ | _) <;> decide +kernel
  simpa only [UInt8.ofFin_toFin] using all b.toFin

theorem digitValue_present (pre : Option RadixPrefix) (b : UInt8) :
    (digitValue pre b).isSome = Lexer.numericDigit b pre := by
  rw [← decoded_eq]
  unfold decoded
  cases Lexer.numericDigit b pre <;> rfl

private theorem separator (b : UInt8) (need : Bool) :
    (b == 95 && !need) = true ↔ b.toNat = 95 ∧ need = false := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  exact and_congr UInt8.toNat_inj.symm Iff.rfl

theorem readDigits_eq (raw : String) (pre : Option RadixPrefix) (i n : Nat) (need : Bool) :
    number.readDigits raw pre i n need =
      if h : i < raw.utf8ByteSize then
        let b := raw.getUtf8Byte i h
        if b.toNat = 95 ∧ need = false then number.readDigits raw pre (i+1) n true
        else match digitValue pre b with
          | none => none
          | some d => number.readDigits raw pre (i+1) (n * radix pre + d) false
      else if need then none else some n := by
  rw [number.readDigits.eq_1]
  split
  · rename_i h
    let b := raw.getUtf8Byte i h
    change (if b == 95 && !need then _ else if Lexer.numericDigit b pre then _ else none) = _
    simp only [separator]
    rw [← decoded_eq]
    unfold decoded
    split
    · rfl
    · split <;> rfl
  · rfl

end ViveProofs.Grammar.Lexical
