-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Floating
import ViveProofs.Text.Signed
import ViveProofs.Arithmetic.Ambient.Operands
import ViveProofs.Arithmetic.Floating.Encoding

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
open Arithmetic.Floating (Fields Valid encoding encode value significand scale)
open Arithmetic.Ambient (bits_word wordBits_nat)

def Parts (src ds exp : List Char) :=
  src = '0'::'x'::(ds ++ 'p'::exp) ∧ 'p' ∉ ds ∧ 'p' ∉ exp

theorem parts_iff : parts? cs = some (ds,ex) ↔ Parts cs ds ex := by
  constructor
  · intro h
    unfold parts? at h
    split at h
    · rename_i raw
      split at h
      · rename_i a b eq
        cases Option.some.inj h
        obtain ⟨chars,h1,h2⟩ := (Text.splitOn_two _ _).mp eq
        exact ⟨congrArg (fun xs => '0'::'x'::xs) chars,h1,h2⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl,x,y⟩
    have parts : (String.mk (ds ++ 'p'::ex)).splitOn "p" = [String.mk ds, String.mk ex] :=
      (Text.splitOn_two _ _).mpr ⟨rfl,x,y⟩
    simp [parts?,parts]

def Spelled (p : Precision) (src : String) (n : Nat) (t : Int) :=
  ∃ ds es, Parts src.toList ds (es ++ suffix p) ∧ ds ≠ [] ∧ Digits ds 0 n ∧ Text.Signed (String.mk es) t

theorem coefficient_iff : coefficient? p src = some (n,t) ↔ Spelled p src n t := by
  simp [coefficient?, Spelled, Option.bind_eq_some, guard, unsuffix_iff, Text.decimalInt_iff, digits_iff, parts_iff]
  constructor
  · rintro ⟨ds,_,part,nonempty,_,digit,exp,rfl,dec,rfl⟩
    exact ⟨ds,exp,part,nonempty,digit,dec⟩
  · rintro ⟨ds,es,part,nonempty,digits,exp⟩
    exact ⟨ds,_,part,nonempty,n,digits,es,rfl,exp,rfl⟩

private theorem decoded (eq : decode p x = .finite false n t) : candidate p n t = x := by
  obtain ⟨v,valid,rfl,same⟩ := (Arithmetic.Floating.decode_iff ..).mp eq
  unfold value at same
  split at same
  · obtain ⟨pos,rfl,rfl⟩ := Number.finite.inj same
    have frac := valid.2
    simp only [candidate, encode, encoding, pos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    by_cases low : v.exponent = 0
    · simp [significand,low,frac]
    · have k : (scale p v + p.bias + p.fractionBits).toNat = v.exponent := by
        change ((Int.ofNat (max 1 v.exponent) - p.bias - p.fractionBits) + p.bias + p.fractionBits).toNat = _
        rw [Nat.max_eq_right (by omega),show Int.ofNat v.exponent = (v.exponent : Int) by rfl]
        omega
      simp [significand,low,k,show ¬p.unit+v.fraction < p.unit by omega, Nat.add_sub_cancel_left]
  · split at same <;> contradiction

theorem verified_iff : verified? p n t = some x ↔ decode p x = .finite false n t := by
  constructor
  · intro h
    unfold verified? at h
    dsimp only at h
    split at h
    · rename_i m u e
      by_cases ok : m = n ∧ u = t
      · simp [guard,ok] at h
        simpa [h,ok.1,ok.2] using e
      · simp [guard,ok] at h; contradiction
    · contradiction
  · intro h
    simp [verified?,decoded h,h,guard]

theorem literal_iff : read? p src = some w ↔
    ∃ n t x, Spelled p src n t ∧ decode p x = .finite false n t ∧ wordBits x = w := by
  simp [read?,Option.bind_eq_some,coefficient_iff,verified_iff]

end ViveProofs.Renderer.Floating.Ambient.Formula
