-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Formula.Literal
import ViveProofs.Wire.Decimal

/-!
# Reading the hexadecimal token written for a finite coefficient

Base-sixteen digit generation and the signed decimal exponent
recover their original unbounded integer values. The literal
therefore parses back to any nonnegative finite representation
whose decoded coefficient and scale were used by the writer.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient
open Vive.C.Floating.Ambient.Literal
open Codes.CHeader (Digits suffix)
open Grammar.ByteLiterals (Nibble hex_iff)

private theorem nibble (d : Nat) (h : d < 16) : Nibble d.digitChar d ∧ d.digitChar ≠ 'p' := by
  rw [← hex_iff]
  have bound : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
    d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem digits_aux (fuel : Nat) (lt : n < fuel) (tail : Digits cs n value) (end_ : 'p' ∉ cs) :
    let ds := Nat.toDigitsCore 16 fuel n cs
    ds ≠ [] ∧ Digits ds 0 value ∧ 'p' ∉ ds := by
  induction fuel generalizing cs n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨h,ne⟩ := nibble (n%16) (by omega)
    have pref : Digits ((n%16).digitChar::cs) (n/16) value := .next h (by
      rw [show 16*(n/16)+n%16 = n by omega]
      exact tail)
    have clean : 'p' ∉ (n%16).digitChar::cs := by simp [Ne.symm ne,end_]
    rw [Nat.toDigitsCore]
    split
    · rename_i zero
      rw [zero] at pref
      exact ⟨by simp,pref,clean⟩
    · exact ih (by omega) pref clean

private theorem digits_written (n : Nat) :
    Nat.toDigits 16 n ≠ [] ∧ Digits (Nat.toDigits 16 n) 0 n ∧ 'p' ∉ Nat.toDigits 16 n :=
  digits_aux (n+1) (by omega) .done (by simp)

private theorem natural_written (n : Nat) : Text.Natural (toString n) n ∧ 'p' ∉ (toString n).toList := by
  have numeral := Wire.Numeral.rendered n
  refine ⟨(Text.toNat_iff _).mp numeral.parse,fun h => ?_⟩
  have := numeral.digits 'p' h
  contradiction

private theorem exponent_written (t : Int) : Text.Signed (toString t) t ∧ 'p' ∉ (toString t).toList := by
  cases t with
  | ofNat n =>
    obtain ⟨val,no⟩ := natural_written n
    exact ⟨.plain val,no⟩
  | negSucc n =>
    obtain ⟨val,no⟩ := natural_written (n+1)
    refine ⟨.minus val, ?_⟩
    change 'p' ∉ ('-' :: (toString (n+1)).toList)
    simp
    exact no

def written (p : Precision) (n : Nat) (t : Int) :=
  "0x" ++ String.mk (Nat.toDigits 16 n) ++ "p" ++ toString t ++ String.mk (suffix p)

theorem spelled_written (p : Precision) (n : Nat) (t : Int) : Spelled p (written p n t) n t := by
  obtain ⟨more,ds,no⟩ := digits_written n
  obtain ⟨exp,clean⟩ := exponent_written t
  have last : 'p' ∉ suffix p := by cases p <;> decide
  refine ⟨_,(toString t).toList,⟨?_,no,by rw [List.mem_append,not_or]; exact ⟨clean,last⟩⟩,more,ds,exp⟩
  simp [written,List.append_assoc]

theorem fields_roundtrip (p : Precision) (n : Nat) (t : Int) :
    coefficient? p (written p n t) = some (n,t) := coefficient_iff.mpr (spelled_written ..)

theorem written_roundtrip (h : decode p x = .finite false n t) :
    read? p (written p n t) = some (wordBits x) := literal_iff.mpr ⟨n,t,x,spelled_written ..,h,rfl⟩

end ViveProofs.Renderer.Floating.Ambient.Formula
