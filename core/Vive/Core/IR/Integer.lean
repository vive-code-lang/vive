-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Decimal
import Vive.Core.IR.Word
import Vive.Core.Result

namespace Vive.Core

/-- Legal values and object representation. Arithmetic chooses its overflow
    behavior at the use site. The worker ABI may pass an object or its address. -/
structure IntRep where
  signed : Bool
  width : IR.WordWidth
  deriving Inhabited, Repr, DecidableEq

/-! Value bounds for fixed-width integers, including the wider C targets. -/
namespace IntegerBounds

@[simp] abbrev pow2 (width : Nat) : Int := 2 ^ width

@[inline] private def bit (width : Nat) : Int := Int.ofNat (1 <<< width)

@[csimp] private theorem pow2_eq_bit : pow2 = bit := by
  funext width
  simp [pow2,bit,Nat.shiftLeft_eq,Int.natCast_pow]

@[simp] abbrev lower (signed : Bool) (width : Nat) : Int := if signed then -(pow2 (width - 1)) else 0
@[simp] abbrev upper (signed : Bool) (width : Nat) : Int := pow2 (if signed then width - 1 else width) - 1

end IntegerBounds

namespace IntRep

def bits (r : IntRep) := r.width.bits
def lower (r : IntRep) : Int := IntegerBounds.lower r.signed r.bits
def upper (r : IntRep) : Int := IntegerBounds.upper r.signed r.bits
def spelling (r : IntRep) := (if r.signed then "i" else "u") ++ toString r.bits
def ctype (r : IntRep) := (if r.signed then "int" else "uint") ++ toString r.bits ++ "_t"

/-- Apply the constructor to each closed representation so a lookup can
    reuse immutable values, including the full integer domains. -/
@[inline] def byName? (make : IntRep → α) : String → Option α
  | "u8" => some (make ⟨false,.u8⟩) | "i8" => some (make ⟨true,.u8⟩)
  | "u16" => some (make ⟨false,.u16⟩) | "i16" => some (make ⟨true,.u16⟩)
  | "u32" => some (make ⟨false,.u32⟩) | "i32" => some (make ⟨true,.u32⟩)
  | "u64" => some (make ⟨false,.u64⟩) | "i64" => some (make ⟨true,.u64⟩)
  | _ => none

def ofName? : String → Option IntRep := byName? id

theorem byName?_eq_map (make : IntRep → α) (n : String) :
    byName? make n = (ofName? n).map make := by
  unfold ofName? byName?
  split <;> rfl

/-- Interpret the low bits in two's complement for signed representations. -/
def decode (r : IntRep) (raw : UInt64) : Int :=
  (Int.ofNat raw.toNat - r.lower) % IntegerBounds.pow2 r.bits + r.lower

/-- At each width the native integer type reads the same low bits
    and sign as the mathematical decoder. -/
private def decodeCarrier (r : IntRep) (raw : UInt64) : Int :=
  match r.width with
  | .u8 => if r.signed then raw.toUInt8.toInt8.toInt else .ofNat raw.toUInt8.toNat
  | .u16 => if r.signed then raw.toUInt16.toInt16.toInt else .ofNat raw.toUInt16.toNat
  | .u32 => if r.signed then raw.toUInt32.toInt32.toInt else .ofNat raw.toUInt32.toNat
  | .u64 => if r.signed then raw.toInt64.toInt else .ofNat raw.toNat

@[csimp] private theorem decode_eq_carrier : decode = decodeCarrier := by
  funext ⟨sign,width⟩ raw
  have bound := UInt64.toNat_lt raw
  cases sign <;> cases width <;>
    simp [decode, decodeCarrier, lower, bits, IR.WordWidth.bits,
      Int8.toInt, Int16.toInt, Int32.toInt, Int64.toInt, BitVec.toInt] <;> omega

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

theorem decode_word (x : UInt64) : word.rep.decode x = (x.toNat : Int) := by
  have lt := x.toNat_lt
  change ((x.toNat : Int) - 0) % (2^64) + 0 = _
  omega

/-- Each representation has a single full domain. Reuse those bounds
    across checks and evaluations. -/
@[inline] private def atWidth (width : IR.WordWidth) (signed : Bool) : IntDomain :=
  if signed then full ⟨true,width⟩ else full ⟨false,width⟩

private def sharedFull (r : IntRep) : IntDomain :=
  match r.width with
  | .u8 => atWidth .u8 r.signed
  | .u16 => atWidth .u16 r.signed
  | .u32 => atWidth .u32 r.signed
  | .u64 => atWidth .u64 r.signed

@[csimp] private theorem full_eq_sharedFull : full = sharedFull := by
  funext ⟨sign,width⟩
  cases sign <;> cases width <;> rfl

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
def shifts (op : IntFn) := op matches .shiftL | .shiftR | .shl | .shr
def compares (op : IntFn) := op matches .eq | .lt | .le
def unary (op : IntFn) := op matches .set | .cast | .bits | .neg

end IntFn

structure IntOp where
  fn : IntFn
  src : IntRep
  dst : IntDomain
  deriving Repr, Inhabited

/-- A count uses all of its encoded bits. The data width determines
    which counts succeed or which low bits a masked shift observes. -/
def IntOp.rightRep (op : IntOp) : IntRep :=
  if op.fn.shifts then IntDomain.word.rep else op.src

/-- A signed value fits the unsigned interval only after a successful cast.
    Unsigned transfers to word cannot refuse. -/
def IntOp.transfersToWord (op : IntOp) (ok : Bool) : Bool :=
  (op.fn matches .set | .cast | .bits) &&
    (!op.src.signed || (ok && op.fn matches .cast)) && op.dst == .word

def intWord (x : Int) : UInt64 := (x % IntegerBounds.pow2 64).toNat.toUInt64

/-- The native conversion retains the low 64 bits of any integer. -/
private def encodeCarrier (x : Int) := x.toInt64.toUInt64

@[csimp] private theorem intWord_eq_carrier : intWord = encodeCarrier := by
  funext x
  apply UInt64.toNat_inj.mp
  change (intWord x).toNat = (BitVec.ofInt 64 x).toNat
  simp [intWord]
  omega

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
    | .shiftL | .shl => a * IntegerBounds.pow2 shift
    | .shiftR | .shr => a / IntegerBounds.pow2 shift
    | .band => (x &&& y).toNat | .bor => (x ||| y).toNat | .xor => (x ^^^ y).toNat
    | .eq => if a == b then 1 else 0
    | .lt => if a < b then 1 else 0
    | .le => if a ≤ b then 1 else 0
  if op.fn.checked && !op.dst.contains n then none
  return intWord (op.dst.rep.decode (intWord n))

theorem IntRep.decode_i64 (w : UInt64) : (IntRep.mk true .u64).decode w = w.toBitVec.toInt := by
  have lt := w.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond]
  change ((w.toNat:Int) - -(2^63)) % (2^64) + -(2^63) =
    if 2*w.toNat < 2^64 then (w.toNat:Int) else (w.toNat:Int)-2^64
  split <;> omega

theorem IntRep.encode_decode64 (signed : Bool) (w : UInt64) : intWord ((IntRep.mk signed .u64).decode w) = w := by
  apply UInt64.toNat_inj.mp
  have lt := w.toNat_lt
  cases signed <;> simp [intWord,IntRep.decode,IntRep.bits,IR.WordWidth.bits,IntRep.lower,IntegerBounds.lower] <;> omega

end Vive.Core
