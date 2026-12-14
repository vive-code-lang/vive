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

/-- Reuse names and bounds by applying the function to closed representations. -/
@[simp] private abbrev shared (make : IntRep → α) := make

@[inline] private def closed (make : IntRep → α) (r : IntRep) : α :=
  let choose := fun w => if r.signed then make ⟨true,w⟩ else make ⟨false,w⟩
  match r.width with
  | .u8 => choose .u8 | .u16 => choose .u16
  | .u32 => choose .u32 | .u64 => choose .u64

@[csimp] private theorem shared_eq_closed : @shared = @closed := by
  funext α make ⟨sign,width⟩
  cases sign <;> cases width <;> rfl

def lower : IntRep → Int := shared fun r => IntegerBounds.lower r.signed r.bits
def upper : IntRep → Int := shared fun r => IntegerBounds.upper r.signed r.bits
def spelling : IntRep → String := shared fun r => (if r.signed then "i" else "u") ++ toString r.bits
def ctype : IntRep → String := shared fun r => (if r.signed then "int" else "uint") ++ toString r.bits ++ "_t"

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
@[inline] private def carrier (r : IntRep) (raw : UInt64) : UInt64 :=
  match r.width with
  | .u8 => if r.signed then raw.toUInt8.toInt8.toInt64.toUInt64 else raw.toUInt8.toUInt64
  | .u16 => if r.signed then raw.toUInt16.toInt16.toInt64.toUInt64 else raw.toUInt16.toUInt64
  | .u32 => if r.signed then raw.toUInt32.toInt32.toInt64.toUInt64 else raw.toUInt32.toUInt64
  | .u64 => raw

private def decodeCarrier (r : IntRep) (raw : UInt64) : Int :=
  let w := carrier r raw
  if r.signed then w.toInt64.toInt else (w.toNat : Int)

@[csimp] private theorem decode_eq_carrier : decode = decodeCarrier := by
  funext ⟨sign,width⟩ raw
  have bound := UInt64.toNat_lt raw
  cases sign <;> cases width <;>
    simp [decodeCarrier, carrier] <;>
    simp [decode, lower, bits, IR.WordWidth.bits,
      Int8.toInt, Int16.toInt, Int32.toInt, Int64.toInt, BitVec.toInt] <;> omega

end IntRep

structure IntDomain where
  rep : IntRep
  lo : Int
  hi : Int
  deriving Inhabited, Repr, DecidableEq

namespace IntDomain

def full : IntRep → IntDomain := IntRep.shared fun r => ⟨r,r.lower,r.upper⟩
def octet := full ⟨false,.u8⟩
def word := full ⟨false,.u64⟩

theorem decode_word (x : UInt64) : word.rep.decode x = (x.toNat : Int) :=
  congrFun (congrFun IntRep.decode_eq_carrier word.rep) x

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

/-- Store the low bits of a result with the required sign or zero extension. -/
@[simp] abbrev IntRep.canonical (r : IntRep) (w : UInt64) := intWord (r.decode w)

@[csimp] private theorem canonical_eq_carrier : IntRep.canonical = IntRep.carrier := by
  funext r w
  simp only [IntRep.canonical, IntRep.decode_eq_carrier, IntRep.decodeCarrier, intWord_eq_carrier, encodeCarrier]
  split
  · simp
  · rw [Int.toInt64, Int64.ofInt_eq_ofNat, ←UInt64.toInt64_ofNat']
    simp

def IntOp.eval (op : IntOp) (x y : UInt64) : Option UInt64 :=
  let decode := op.src.decode
  let encode := fun w => some (op.dst.rep.canonical w)
  let store := fun n => if op.fn.checked && !op.dst.contains n then none else encode (intWord n)
  match op.fn with
  | .set | .bits => encode (op.src.canonical x)
  | .cast => store (decode x)
  | .add | .wrapAdd => store (decode x + decode y)
  | .sub | .wrapSub => store (decode x - decode y)
  | .mul | .wrapMul => store (decode x * decode y)
  | .neg => store (-(decode x))
  | .div | .rem =>
    let b := decode y
    if b == 0 then none else store (if op.fn == .div then (decode x).tdiv b else (decode x).tmod b)
  | .shiftL | .shl | .shiftR | .shr =>
    if op.fn.checked && y.toNat ≥ op.src.bits then none else
    let scale := IntegerBounds.pow2 (y.toNat % op.src.bits)
    store (if op.fn matches .shiftL | .shl then decode x * scale else decode x / scale)
  | .band => encode (x &&& y) | .bor => encode (x ||| y) | .xor => encode (x ^^^ y)
  | .eq => store (if decode x == decode y then 1 else 0)
  | .lt => store (if decode x < decode y then 1 else 0)
  | .le => store (if decode x ≤ decode y then 1 else 0)

theorem IntRep.decode_i64 (w : UInt64) : (IntRep.mk true .u64).decode w = w.toBitVec.toInt :=
  congrFun (congrFun IntRep.decode_eq_carrier ⟨true,.u64⟩) w

theorem IntRep.encode_decode64 (signed : Bool) (w : UInt64) : intWord ((IntRep.mk signed .u64).decode w) = w :=
  congrFun (congrFun canonical_eq_carrier ⟨signed,.u64⟩) w

end Vive.Core
