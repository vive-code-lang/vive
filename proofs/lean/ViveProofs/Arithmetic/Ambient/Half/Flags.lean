-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Half.Answer
import ViveProofs.Arithmetic.Ambient.Exceptions

/-!
# Exception conditions for a gradual half conversion

Signaling NaNs raise invalid. A finite widening is exact. A finite
narrowing raises overflow when rounding to the destination precision
with unbounded exponent carries above its largest binade. Loss
occurs on overflow or a nonzero fractional remainder at the
destination spacing. Underflow requires loss and tininess. The
tininess policy can use the input magnitude or the magnitude after
rounding to eleven significant digits with unbounded exponent.
-/

namespace ViveProofs.Arithmetic.Ambient.Half

open Vive.IEEE (Precision)
open Vive.IEEE.Ambient.Half (Cast)
open Floating (Fields significand)
open Binary16 (lastNormal firstNormal places trim)

def Overflow (p : Precision) (d : Direction) (v : Fields) :=
  v.exponent < p.special ∧ (lastNormal p < v.exponent ∨ v.exponent = lastNormal p ∧ Selected p d v 2048)

def overflow (p : Precision) (d : Direction) (v : Fields) : Bool :=
  v.exponent < p.special && (v.exponent > lastNormal p || (v.exponent == lastNormal p && count p d v == 2048))

def Loss (p : Precision) (d : Direction) (v : Fields) :=
  Overflow p d v ∨ v.exponent < p.special ∧ ¬2^places p v ∣ significand p v

def inexact (p : Precision) (d : Direction) (v : Fields) :=
  overflow p d v || (v.exponent < p.special && significand p v % 2^places p v != 0)

def Tiny (p : Precision) (how : Tininess) (d : Direction) (v : Fields) :=
  significand p v ≠ 0 ∧ v.exponent < firstNormal p ∧
    (how = .before ∨ v.exponent + 1 < firstNormal p ∨ ¬Cell (significand p v) (2^trim p) 2048 d)

def tiny (p : Precision) (how : Tininess) (d : Direction) (v : Fields) : Bool :=
  significand p v != 0 && v.exponent < firstNormal p &&
    (how == .before || v.exponent + 1 < firstNormal p || coefficient (significand p v) (2^trim p) d != 2048)

theorem overflow_iff : overflow p d v ↔ Overflow p d v := by
  simp [overflow,Overflow,Selected,count,coefficient_iff (Nat.two_pow_pos _)]

theorem inexact_iff : inexact p d v ↔ Loss p d v := by
  simp [inexact,Loss,overflow_iff,Nat.dvd_iff_mod_eq_zero]

theorem tiny_iff : tiny p how d v ↔ Tiny p how d v := by
  simp [tiny,Tiny,coefficient_iff (Nat.two_pow_pos _),and_assoc,or_assoc]

theorem exclusive (v : Fields) (h : Overflow p d v) : ¬Tiny p t d v := by
  have h' := Binary16.last_eq p
  intro low
  have := low.2.1
  rcases h.2 with high | ⟨high,_⟩ <;> omega

def raised (r : Mode) (how : Tininess) : (c : Cast) → BitVec c.src → Flags
  | .widen _, x => { invalid := signaling (Binary16.decoded x) }
  | .narrow _, x =>
    let dir := narrowMode r x
    let v := Floating.unpack .binary32 x
    let loss := inexact .binary32 dir v
    { invalid := signaling (Vive.IEEE.decode .binary32 x), overflow := overflow .binary32 dir v,
      inexact := loss, underflow := tiny .binary32 how dir v && loss }

theorem widening (p : Vive.IEEE.Ambient.Half.Policy) (x : Binary16.Raw) :
    raised r how (.widen p) x = {invalid := signaling (Binary16.decoded x)} := rfl

theorem narrowing (p : Vive.IEEE.Ambient.Half.Policy) (x : Binary16.Single) :
    let f := raised r how (.narrow p) x
    let d := narrowMode r x
    let v := Floating.unpack .binary32 x
    f.invalid = signaling (Vive.IEEE.decode .binary32 x) ∧ f.divideZero = false ∧
      (f.overflow ↔ Overflow .binary32 d v) ∧ (f.underflow ↔ Tiny .binary32 how d v ∧ Loss .binary32 d v) ∧
      (f.inexact ↔ Loss .binary32 d v) := by
  simp only [raised,Bool.and_eq_true,overflow_iff,tiny_iff,inexact_iff,true_and,and_true,iff_self]

end ViveProofs.Arithmetic.Ambient.Half
