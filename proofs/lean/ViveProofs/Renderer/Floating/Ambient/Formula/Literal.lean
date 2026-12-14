-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Floating
import ViveProofs.Text.Signed
import ViveProofs.Arithmetic.Ambient.Operands
import ViveProofs.Arithmetic.Floating.Conversion

/-!
# Exact interpretation of hexadecimal formula tokens

A finite literal has a nonempty hexadecimal coefficient, a binary
exponent in signed decimal, and the suffix for its precision.
The reader accepts its coefficient and exponent exactly when they
are the decoded fields of the returned positive representation.
Thus each accepted spelling transports its mathematical dyadic value
without a rounding step.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient
open Vive.C.Floating.Ambient.Literal
open Codes.CHeader (Digits digits_iff suffix unsuffix_iff)
open Arithmetic.Floating (finite_of_decode decode_inj decode_eq significand_spec)
open Arithmetic.Ambient (bits_word wordBits_nat)

def Parts (src ds exp : List Char) :=
  src = '0'::'x'::(ds ++ 'p'::exp) ∧ 'p' ∉ ds ∧ 'p' ∉ exp

theorem parts_iff : parts? cs = some (ds,ex) ↔ Parts cs ds ex := by
  unfold parts? Parts
  split
  · simp [Codes.CHeader.split_iff, Codes.CHeader.Split]
  · simp_all

def Spelled (p : Precision) (src : String) (n : Nat) (t : Int) :=
  ∃ ds es, Parts src.toList ds (es ++ suffix p) ∧ ds ≠ [] ∧ Digits ds 0 n ∧ Text.Signed (String.mk es) t

theorem coefficient_iff : coefficient? p src = some (n,t) ↔ Spelled p src n t := by
  simp [coefficient?, Spelled, Option.bind_eq_some, guard, unsuffix_iff, Text.decimalInt_iff, digits_iff, parts_iff]
  constructor
  · rintro ⟨ds,_,part,nonempty,_,digit,exp,rfl,dec,rfl⟩
    exact ⟨ds,exp,part,nonempty,digit,dec⟩
  · rintro ⟨ds,es,part,nonempty,digits,exp⟩
    exact ⟨ds,_,part,nonempty,n,digits,es,rfl,exp,rfl⟩

private theorem decoded (eq : decode p x = .finite false n t) : p.rounded false (t + p.fractionBits) n = x := by
  obtain ⟨fits, low, high, lead⟩ := finite_of_decode eq
  have hi : t + p.fractionBits ≤ p.bias := by omega
  have r := significand_spec (s := false) (by omega) hi (Nat.le_of_lt fits) (by omega)
  apply decode_inj
  rw [eq, decode_eq, r.finite_value hi fits, Int.add_sub_cancel]

theorem verified_iff : verified? p n t = some x ↔ decode p x = .finite false n t := by
  refine ⟨?_, fun h => by simp [verified?, decoded h, h, guard]⟩
  simp only [verified?]
  split
  · rename_i m u eq
    simp [guard, Option.bind_eq_some]
    rintro rfl rfl rfl
    exact eq
  · simp

theorem literal_iff : read? p src = some w ↔
    ∃ n t x, Spelled p src n t ∧ decode p x = .finite false n t ∧ wordBits x = w := by
  simp [read?,Option.bind_eq_some,coefficient_iff,verified_iff]

end ViveProofs.Renderer.Floating.Ambient.Formula
