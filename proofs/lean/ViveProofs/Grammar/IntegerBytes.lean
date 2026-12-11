-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer.ASCII

/-! Normalize the implementation's byte comparisons and ASCII case folding
    to mathematical digit values in the S-LEX-001 integer rule. -/

namespace ViveProofs.Grammar.Lexical

open Vive.Surface

def radix (hex : Bool) : Nat := if hex then 16 else 10

/-- ASCII decimal digits denote 0 through 9 in either radix. The two
    hexadecimal letter ranges denote 10 through 15. -/
def digitValue (hex : Bool) (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if hex ∧ 65 ≤ n ∧ n ≤ 70 then some (n - 65 + 10)
  else if hex ∧ 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else none

theorem digitValue_separator (hex : Bool) (b : UInt8) (h : b.toNat = 95) :
    digitValue hex b = none := by simp [digitValue, h]

private def decimal (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def hexadecimal (b : UInt8) : Bool :=
  decimal b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

private def decoded (hex : Bool) (b : UInt8) : Option Nat :=
  if decimal b then some (b - 48).toNat
  else if hex && hexadecimal b then some ((b ||| 32).toNat - 97 + 10)
  else none

private theorem decoded_eq (hex : Bool) (b : UInt8) : decoded hex b = digitValue hex b := by
  have all : ∀ i : Fin 256, decoded hex (UInt8.ofFin i) = digitValue hex (UInt8.ofFin i) := by
    cases hex <;> decide +kernel
  simpa only [UInt8.ofFin_toFin] using all b.toFin

private theorem separator (b : UInt8) (need : Bool) :
    (b == 95 && !need) = true ↔ b.toNat = 95 ∧ need = false := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  exact and_congr UInt8.toNat_inj.symm Iff.rfl

theorem readDigits_eq (raw : String) (hex : Bool) (i n : Nat) (need : Bool) :
    number.readDigits raw hex i n need =
      if h : i < raw.utf8ByteSize then
        let b := raw.getUtf8Byte i h
        if b.toNat = 95 ∧ need = false then number.readDigits raw hex (i+1) n true
        else match digitValue hex b with
          | none => none
          | some d => number.readDigits raw hex (i+1) (n * radix hex + d) false
      else if need then none else some n := by
  rw [number.readDigits.eq_1]
  split
  · rename_i h
    let b := raw.getUtf8Byte i h
    change (if b == 95 && !need then _ else if decimal b then _ else if hex && hexadecimal b then _ else none) = _
    simp only [separator]
    rw [← decoded_eq]
    unfold decoded
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i yes
          have hhex := (Bool.and_eq_true_iff.mp yes).1
          subst hex
          rfl
        · rfl
  · rfl

end ViveProofs.Grammar.Lexical
