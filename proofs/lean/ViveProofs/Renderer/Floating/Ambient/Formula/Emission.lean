-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Scalar
import ViveProofs.Renderer.Floating.Ambient.Formula.Written
import ViveProofs.Arithmetic.Floating.Observation

/-!
# Every emitted floating formula literal denotes its original value

A finite value is written as its exact hexadecimal significand and
binary exponent at the declared precision. For a negative encoding,
unary minus toggles the sign after reading the positive token.
Special encodings use an integer constant and a raw bitcast. The
result covers subnormals, both zero signs, infinities and every NaN
payload for both precisions.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient
open Vive.Core.Native (fpLiteral)
open Vive.C.Floating.Ambient.Literal
open Arithmetic.Ambient (wordBits_nat bits_word)
open Arithmetic.Floating (decode_negate flip)

def rawToken (p : Precision) (w : UInt64) := "vv_ieee_" ++ p.spelling ++ "(" ++ s!"UINT{p.width}_C({w})" ++ ")"

def signedToken (s : Bool) (token : String) := if s then "(-" ++ token ++ ")" else token

def constant (p : Precision) (raw : UInt64) : Number → String
  | .finite s n t => signedToken s (written p n t)
  | _ => rawToken p raw

private theorem suffix_text (p : Precision) :
    (if p == .binary32 then "f" else "") = String.mk (Codes.CHeader.suffix p) := by cases p <;> rfl

private theorem signed_text (x k : Nat) (val : String) :
    (if x < k then val else "(-" ++ val ++ ")") = signedToken (decide (k ≤ x)) val := by
  unfold signedToken
  by_cases h : x < k
  · simp [h,show ¬k ≤ x by omega]
  · simp [h,show k ≤ x by omega]

theorem fpLiteral_eq (p : Precision) (x : Raw p) :
    fpLiteral p (wordBits x) = constant p (wordBits x) (decode p x) := by
  let e := x.toNat / p.unit % 2^p.exponentBits
  let f := x.toNat % p.unit
  have showString (s : String) : toString s = s := rfl
  simp only [fpLiteral,Id.run,wordBits_nat,suffix_text,signed_text]
  unfold decode
  dsimp only
  simp only [show 2^p.fractionBits = p.unit from rfl,
    show x.toNat / p.unit % 2^p.exponentBits = e from rfl,
    show x.toNat % p.unit = f from rfl]
  by_cases special : e = p.special
  · simp only [beq_iff_eq,special,↓reduceIte]
    split <;> rfl
  · simp only [beq_iff_eq,special,↓reduceIte]
    by_cases bot : e = 0
    · simp [bot,constant,written,signedToken,showString,String.append_assoc]
    · simp [bot,constant,written,signedToken,showString,String.append_assoc,Nat.max_eq_right (show 1 ≤ e by omega),Nat.add_comm]

inductive Denotes (p : Precision) : String → Raw p → Prop where
  | positive (val : read? p token = some (wordBits x)) : Denotes p token x
  | negative (val : read? p token = some (wordBits x)) : Denotes p ("(-" ++ token ++ ")") (negate p x)
  | transport (x : Raw p) : Denotes p (rawToken p (wordBits x)) x

theorem fpLiteral_denotes (p : Precision) (x : Raw p) : Denotes p (fpLiteral p (wordBits x)) x := by
  rw [fpLiteral_eq]
  cases eq : decode p x with
  | infinity | nan => exact .transport x
  | finite s n t =>
    cases s with
    | false => exact .positive (written_roundtrip eq)
    | true =>
      have pos : decode p (negate p x) = .finite false n t := by rw [decode_negate,eq]; rfl
      have h := Denotes.negative (written_roundtrip pos)
      have twice : negate p (negate p x) = x := by simp [negate,BitVec.xor_assoc]
      rw [twice] at h
      exact h

end ViveProofs.Renderer.Floating.Ambient.Formula
