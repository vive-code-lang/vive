-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Decimal
import Vive.Core.IR.Integer.Powers
import Vive.Core.IR.Word
import Vive.Core.Result

namespace Vive.Core

/-- Legal values and object representation. Arithmetic chooses its overflow
    behavior at the use site. The worker ABI may pass an object or its address. -/
structure IntRep where
  signed : Bool
  width : IR.WordWidth
  deriving Inhabited, Repr, DecidableEq

attribute [local csimp] shiftPowers_eq

namespace IntRep

def bits (r : IntRep) := r.width.bits
def lower (r : IntRep) : Int := if r.signed then -(2 ^ (r.bits - 1)) else 0
def upper (r : IntRep) : Int := 2 ^ (if r.signed then r.bits - 1 else r.bits) - 1
def spelling (r : IntRep) := (if r.signed then "i" else "u") ++ toString r.bits
def ctype (r : IntRep) := (if r.signed then "int" else "uint") ++ toString r.bits ++ "_t"

def ofName? : String → Option IntRep
  | "u8" => some ⟨false,.u8⟩ | "i8" => some ⟨true,.u8⟩
  | "u16" => some ⟨false,.u16⟩ | "i16" => some ⟨true,.u16⟩
  | "u32" => some ⟨false,.u32⟩ | "i32" => some ⟨true,.u32⟩
  | "u64" => some ⟨false,.u64⟩ | "i64" => some ⟨true,.u64⟩
  | _ => none

/-- Interpret the low bits in two's complement for signed representations. -/
def decode (r : IntRep) (raw : UInt64) : Int :=
  (Int.ofNat raw.toNat - r.lower) % (2 ^ r.bits) + r.lower

end IntRep

structure IntDomain where
  rep : IntRep
  lo : Int
  hi : Int
  deriving Inhabited, Repr, DecidableEq

namespace IntDomain

def full (r : IntRep) : IntDomain := ⟨r,r.lower,r.upper⟩
def octet := full ⟨false,.u8⟩
def word := full ⟨false,.u64⟩
def unrestricted (d : IntDomain) := d == full d.rep
def contains (d : IntDomain) (n : Int) : Bool := d.lo ≤ n && n ≤ d.hi

def spelling (d : IntDomain) :=
  if d.unrestricted then d.rep.spelling else s!"range<{d.lo},{d.hi},{d.rep.spelling}>"

def parseRange (args : List String) : Result IntDomain := do
  let a :: b :: rest := args | throw "expected range<low,high> or range<low,high,storage>"
  let some lo := decimalInt? a | throw "expected a decimal lower bound"
  let some hi := decimalInt? b | throw "expected a decimal upper bound"
  if hi < lo then throw "empty integer range"
  let reps ← match rest with
    | [] => pure ([.u8,.u16,.u32,.u64].map (IntRep.mk (lo < 0)))
    | [name] =>
      let some rep := IntRep.ofName? name | throw "range storage must be a fixed-width integer"
      pure [rep]
    | _ => throw "expected one storage type after the range bounds"
  let some rep := reps.find? fun r => r.lower ≤ lo && hi ≤ r.upper
    | throw "range does not fit its integer representation"
  return ⟨rep,lo,hi⟩

end IntDomain

inductive IntFn where
  | set | cast | bits | add | sub | mul | div | rem | neg
  | shiftL | shiftR | wrapAdd | wrapSub | wrapMul | band | bor | xor | shl | shr
  | eq | lt | le
  deriving Inhabited, Repr, BEq

namespace IntFn

def parse? : String → Option IntFn
  | "int.set" => some .set | "int.cast" => some .cast | "int.bits" => some .bits
  | "int.add" => some .add | "int.sub" => some .sub | "int.mul" => some .mul
  | "int.div" => some .div | "int.rem" => some .rem | "int.neg" => some .neg
  | "int.wrap_add" => some .wrapAdd | "int.wrap_sub" => some .wrapSub | "int.wrap_mul" => some .wrapMul
  | "int.and" => some .band | "int.or" => some .bor | "int.xor" => some .xor
  | "int.shift_left" => some .shiftL | "int.shift_right" => some .shiftR
  | "int.shl" => some .shl | "int.shr" => some .shr
  | "int.eq" => some .eq | "int.lt" => some .lt | "int.le" => some .le
  | _ => none

def checked (op : IntFn) := op matches .cast | .add | .sub | .mul | .div | .rem | .neg | .shiftL | .shiftR
def compares (op : IntFn) := op matches .eq | .lt | .le
def unary (op : IntFn) := op matches .set | .cast | .bits | .neg

end IntFn

structure IntOp where
  fn : IntFn
  src : IntRep
  dst : IntDomain
  deriving Repr, Inhabited

/-- A signed value fits the unsigned interval only after a successful cast.
    Unsigned transfers to word cannot refuse. -/
def IntOp.transfersToWord (op : IntOp) (ok : Bool) : Bool :=
  (op.fn matches .set | .cast | .bits) &&
    (!op.src.signed || (ok && op.fn matches .cast)) && op.dst == .word

def intWord (x : Int) : UInt64 := (x % 2^64).toNat.toUInt64

def IntOp.eval (op : IntOp) (x y : UInt64) : Option UInt64 := do
  let a := op.src.decode x
  let b := op.src.decode y
  if (op.fn == .div || op.fn == .rem) && b == 0 then none
  if (op.fn matches .shiftL | .shiftR) && y.toNat ≥ op.src.bits then none
  let shift := y.toNat % op.src.bits
  let n : Int := match op.fn with
    | .set | .cast | .bits => a
    | .add | .wrapAdd => a + b
    | .sub | .wrapSub => a - b
    | .mul | .wrapMul => a * b
    | .div => a.tdiv b | .rem => a.tmod b | .neg => -a
    | .shiftL | .shl => a * 2 ^ shift | .shiftR | .shr => a / 2 ^ shift
    | .band => (x &&& y).toNat | .bor => (x ||| y).toNat | .xor => (x ^^^ y).toNat
    | .eq => if a == b then 1 else 0
    | .lt => if a < b then 1 else 0
    | .le => if a ≤ b then 1 else 0
  if op.fn.checked && !op.dst.contains n then none
  return intWord (op.dst.rep.decode (intWord n))

end Vive.Core
