-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

/-!
# Scalar integer values of the native C target

The target has a 32-bit int, exact-width two's-complement types and a
signed 128-bit extension. Integer promotion, the usual arithmetic
conversions, and shift operands follow C11 §§6.3.1.1, 6.3.1.8 and
6.5.7. Integer ranks of equal width are indistinguishable in the
operations here. The target narrows to a signed type by taking the low
bits and shifts a negative value right arithmetically. A partial result
at division, shift, or arithmetic records undefined behavior.
-/

namespace Vive.C.Scalar

inductive CType where
  | fixed (rep : Core.IntRep)
  | wide | uwide | boolean
  deriving DecidableEq, Repr

namespace CType

abbrev int : CType := .fixed ⟨true,.u32⟩
abbrev i64 : CType := .fixed ⟨true,.u64⟩
abbrev u64 : CType := .fixed ⟨false,.u64⟩

/-- Value width for integer conversion and promotion. -/
def bits : CType → Nat
  | .fixed r => r.bits
  | .wide | .uwide => 128
  | .boolean => 1

def signed : CType → Bool
  | .fixed r => r.signed
  | .wide => true
  | .uwide | .boolean => false

def lower (t : CType) : Int := if t.signed then -(2 ^ (t.bits - 1)) else 0
def upper (t : CType) : Int := 2 ^ (if t.signed then t.bits - 1 else t.bits) - 1
abbrev Fits (t : CType) (n : Int) := t.lower ≤ n ∧ n ≤ t.upper

def pattern (t : CType) (n : Int) := (n % 2 ^ t.bits).toNat

/-- C11 6.3.1.2 normalizes zero and nonzero values when storing
    to a boolean object. Other integer types select their low bits. -/
def convert (t : CType) (n : Int) : Int :=
  if t = .boolean then if n = 0 then 0 else 1
  else
    let low := n % 2 ^ t.bits
    if t.signed ∧ 2 ^ (t.bits - 1) ≤ low then low - 2 ^ t.bits else low

def promote (t : CType) : CType := if t.bits < 32 then int else t

def common (x y : CType) : CType :=
  let a := x.promote
  let b := y.promote
  if a.bits < b.bits then b else if b.bits < a.bits then a
  else if a.signed then b else a

end CType

structure Number where
  ty : CType
  val : Int
  deriving DecidableEq, Repr

def converted (t : CType) (n : Int) : Number := ⟨t,t.convert n⟩

def truth (test : Bool) : Number := ⟨.int,if test then 1 else 0⟩

def arithmetic (t : CType) (n : Int) : Option Number :=
  if t.signed ∧ ¬ t.Fits n then none else some (converted t n)

inductive Unary where
  | negate | invert | logicalNot
  deriving DecidableEq, Repr

def unary (op : Unary) (x : Number) : Option Number :=
  let t := x.ty.promote
  match op with
  | .negate => arithmetic t (-x.val)
  | .invert => some (converted t (-x.val - 1))
  | .logicalNot => some (truth (x.val == 0))

inductive Binary where
  | mul | div | rem | add | sub | shl | shr
  | lt | le | gt | ge | eq | ne
  | band | bor | xor
  deriving DecidableEq, Repr

def Binary.type (op : Binary) (a b : CType) : CType :=
  match op with
  | .shl | .shr => a.promote
  | .lt | .le | .gt | .ge | .eq | .ne => .int
  | _ => a.common b

/-- Both operands of a shift are promoted separately. A left shift of a
    signed value requires a nonnegative operand and a representable result. -/
def shift (left : Bool) (x y : Number) : Option Number :=
  let t := x.ty.promote
  if 0 ≤ y.val ∧ y.val < t.bits then
    if left then
      if t.signed ∧ x.val < 0 then none else arithmetic t (x.val * 2 ^ y.val.toNat)
    else some ⟨t,x.val >>> y.val.toNat⟩
  else none

/-- Division truncates toward zero. The quotient must be representable
    for both division and remainder (C11 §6.5.5). -/
def binary (op : Binary) (x y : Number) : Option Number :=
  let t := x.ty.common y.ty
  let a := t.convert x.val
  let b := t.convert y.val
  match op with
  | .shl => shift true x y
  | .shr => shift false x y
  | .add => arithmetic t (a+b)
  | .sub => arithmetic t (a-b)
  | .mul => arithmetic t (a*b)
  | .div => if b ≠ 0 ∧ t.Fits (a.tdiv b) then some ⟨t,a.tdiv b⟩ else none
  | .rem => if b ≠ 0 ∧ t.Fits (a.tdiv b) then some ⟨t,a.tmod b⟩ else none
  | .lt => some (truth (a < b)) | .le => some (truth (a ≤ b))
  | .gt => some (truth (a > b)) | .ge => some (truth (a ≥ b))
  | .eq => some (truth (a == b)) | .ne => some (truth (a != b))
  | .band => some (converted t (t.pattern a &&& t.pattern b : Nat))
  | .bor => some (converted t (t.pattern a ||| t.pattern b : Nat))
  | .xor => some (converted t (t.pattern a ^^^ t.pattern b : Nat))

/-- GCC/Clang generic arithmetic builtins take mathematical operands. The
    assignment to the object and the overflow indication are separate. -/
inductive Builtin where
  | add | sub | mul
  deriving DecidableEq, Repr

def Builtin.exact (op : Builtin) (a b : Int) : Int :=
  match op with | .add => a+b | .sub => a-b | .mul => a*b

end Vive.C.Scalar
