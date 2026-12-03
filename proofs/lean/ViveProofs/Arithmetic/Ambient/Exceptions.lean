-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Status
import ViveProofs.Arithmetic.Ambient.Answer

/-!
# Exceptional primitive operands

A signaling NaN raises invalid. Additional invalid cases come from
the undefined arithmetic combinations, including zero times infinity
and incompatible infinities in an exact sum. A finite nonzero
numerator divided by zero raises division by zero. A negative nonzero
square-root argument raises invalid. The profile records target
choices for tininess detection, ordered quiet-NaN comparisons,
zero-times-infinity with a quiet fused addend, and inexact integer
casts. The model here uses gradual subnormals.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient
open Floating (Exact operand)

structure Profile where
  detect : Tininess := .after
  orderedSignals : Bool := true
  fusedQuietSignals : Bool := false
  truncInexact : Bool := true
  deriving DecidableEq, Repr

def signaling : Number → Bool
  | .nan _ q _ => !q
  | _ => false

def invalidArithmetic (args : List Number) (result : Exact) :=
  args.any signaling || (result == .invalid && !args.any Number.isNaN)

def zeroDivision : Binary → Number → Number → Bool
  | .div, .finite _ n _, .finite _ 0 _ => n != 0
  | _, _, _ => false

def invalidProduct : Number → Number → Bool
  | .infinity .., .finite _ 0 _ | .finite _ 0 _, .infinity .. => true
  | _, _ => false

def ordered : Comparison → Bool
  | .eq | .ne => false
  | _ => true

def invalidComparison (policy : Profile) (op : Comparison) (x y : Number) :=
  signaling x || signaling y || policy.orderedSignals && ordered op && (x.isNaN || y.isNaN)

def fractional : Number → Bool
  | .finite _ n t => n % 2^(-t).toNat != 0
  | _ => false

def rootFlags (p : Precision) (mode : Mode) (x : Raw p) : Flags :=
  match decode p x with
  | .nan _ q _ => {invalid := !q}
  | .infinity s => {invalid := s}
  | .finite _ 0 _ => {}
  | .finite true _ _ => {invalid := true}
  | .finite false n t =>
    let k := ((n.log2 : Int)+t) / 2 - p.fractionBits
    let r := radicand n t k
    let c := rootCoeff (modeDirection mode false) r
    {inexact := c*c != r}

/-- Status newly raised by one evaluation in the selected profile. -/
def raised (policy : Profile) (mode : Mode) : Event → Flags
  | .fromInt p _ n => exactFlags p mode policy.detect (integer n)
  | .convert src dst x =>
    let flags := exactFlags dst mode policy.detect (operand src x)
    {flags with invalid := signaling (decode src x)}
  | .binary p op x y =>
    let a := decode p x
    let b := decode p y
    let result := exactBinary mode op (operand p x) (operand p y)
    let flags := exactFlags p mode policy.detect result
    {flags with invalid := invalidArithmetic [a,b] result, divideZero := zeroDivision op a b}
  | .compare p op x y => {invalid := invalidComparison policy op (decode p x) (decode p y)}
  | .fma p x y z =>
    let a := decode p x
    let b := decode p y
    let c := decode p z
    let result := exactFused mode (operand p x) (operand p y) (operand p z)
    let flags := exactFlags p mode policy.detect result
    {flags with invalid := invalidArithmetic [a,b,c] result || (policy.fusedQuietSignals && invalidProduct a b)}
  | .sqrt p x => rootFlags p mode x
  | .rint p x => {invalid := signaling (decode p x), inexact := fractional (decode p x)}
  | .truncate p _ x _ => {inexact := policy.truncInexact && fractional (decode p x)}

theorem invalid_raised (args : List Number) (result : Exact) :
    invalidArithmetic args result ↔ (∃ x ∈ args, signaling x) ∨
      (result = .invalid ∧ ∀ x ∈ args, ¬ x.isNaN) := by
  simp [invalidArithmetic, List.any_eq_true, List.any_eq_false]

theorem divide_zero (p : Precision) (x y : Raw p) :
    (raised policy mode (.binary p .div x y)).divideZero ↔
      (∃ s m t, decode p x = .finite s m t ∧ m ≠ 0) ∧ (∃ s t, decode p y = .finite s 0 t) := by
  simp only [raised]
  cases decode p x <;> cases decode p y <;> try simp [zeroDivision]
  case finite.finite s m t u n k => cases n <;> cases s <;> cases u <;> simp [zeroDivision,and_assoc]

private theorem root_status (p : Precision) (mode : Mode) (x : Raw p) : NumericStatus (rootFlags p mode x) := by
  unfold rootFlags
  split <;> constructor <;> simp

theorem raised_status (e : Event) (mode : Mode) (policy : Profile) : NumericStatus (raised policy mode e) := by
  have transfer (v : Exact) (valid : v.valid) (p : Precision) (i z : Bool) :
      NumericStatus {exactFlags p mode policy.detect v with invalid := i, divideZero := z} := by
    obtain ⟨a,b,c⟩ := status (p := p) (mode := mode) (how := policy.detect) valid
    exact ⟨a,b,c⟩
  cases e with
  | fromInt _ _ n => exact status (x := integer n) Nat.zero_lt_one
  | convert => exact transfer _ (Floating.operand_valid ..) _ _ _
  | binary p op x y =>
    exact transfer _ (exactBinary_valid mode op (Floating.operand_valid ..) (Floating.operand_valid ..)) _ _ _
  | fma =>
    exact transfer _ (exactFused_valid mode (Floating.operand_valid ..) (Floating.operand_valid ..)
      (Floating.operand_valid ..)) _ _ _
  | sqrt => exact root_status ..
  | compare | rint | truncate => constructor <;> simp [raised]

end ViveProofs.Arithmetic.Ambient
