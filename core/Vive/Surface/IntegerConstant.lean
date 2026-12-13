-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.Surface.IntegerOp
import Vive.Surface.Token

namespace Vive.Surface.IntegerConstant

open Core (intWord)

private def interpret (n : UInt64) (signed : Bool) : Int :=
  if signed && n.toNat >= 2^63 then Int.ofNat n.toNat - 2^64 else Int.ofNat n.toNat

def operation (kind : Option IntegerOp) (path : String) (t : Token) (a b : Int) (signed : Bool) (width : Core.IR.WordWidth) : Except String Int := do
  let truth := fun v : Bool => if v then (1 : Int) else 0
  let bits := fun (v : UInt64) => interpret v signed
  let wrap := (Core.IntRep.mk signed width).decode
  let some op := kind |
    match t.text with
    | "min" => return min a b | "max" => return max a b
    | "<" => return truth (a<b) | ">" => return truth (a>b)
    | "<=" => return truth (a<=b) | ">=" => return truth (a>=b)
    | "==" => return truth (a==b) | "!=" => return truth (a != b)
    | "&&" => return truth (a != 0 && b != 0)
    | "||" => return truth (a != 0 || b != 0)
    | _ => failAt path t.toSite "S_CONSTANT" "expected an integer operator"
  match op with
  | .add => return a+b | .sub => return a-b | .mul => return a*b
  | .wrapAdd => return wrap (intWord a + intWord b)
  | .wrapSub => return wrap (intWord a - intWord b)
  | .wrapMul => return wrap (intWord a * intWord b)
  | .div | .rem =>
    if b == 0 then failAt path t.toSite "S_CONSTANT" "constant division/remainder requires a nonzero divisor"
    return if op == .div then Int.tdiv a b else a-b*(Int.tdiv a b)
  | .band => return bits (intWord a &&& intWord b)
  | .bor => return bits (intWord a ||| intWord b)
  | .xor => return bits (intWord a ^^^ intWord b)
  | .wrapShiftL => return wrap (intWord a <<< (intWord b % width.bits.toUInt64))
  | .wrapShiftR => return wrap (intWord a) / 2^((intWord b).toNat % width.bits)
  | .shiftL | .shiftR =>
    if b < 0 || b >= Int.ofNat width.bits then
      failAt path t.toSite "S_CONSTANT" s!"constant shift count must be within 0..{width.bits-1}"
    if op == .shiftL then
      if a > Int.ofNat ((UInt64.size-1) >>> b.toNat) then failAt path t.toSite "S_CONSTANT" "constant left shift loses unsigned word bits"
      return a*2^b.toNat
    return a / 2^b.toNat

def evaluate (path : String) (t : Token) (a b : Int) (signed : Bool) (width : Core.IR.WordWidth := .u64) :=
  operation (IntegerOp.parse? t.text) path t a b signed width

end Vive.Surface.IntegerConstant
