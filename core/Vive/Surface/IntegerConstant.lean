-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.Surface.IntegerOp
import Vive.Surface.Token

namespace Vive.Surface.IntegerConstant

open Core (intWord)

def operation (kind : Option IntegerOp) (path : String) (t : Token) (a b : Int) (signed : Bool) (width : Core.IR.WordWidth) : Except String Int := do
  let truth := fun v : Bool => if v then (1 : Int) else 0
  let some op := kind |
    match t.text with
    | "min" => return min a b | "max" => return max a b
    | "<" => return truth (a<b) | ">" => return truth (a>b)
    | "<=" => return truth (a<=b) | ">=" => return truth (a>=b)
    | "==" => return truth (a==b) | "!=" => return truth (a != b)
    | "&&" => return truth (a != 0 && b != 0)
    | "||" => return truth (a != 0 || b != 0)
    | _ => failAt path t.toSite "S_CONSTANT" "expected an integer operator"
  let rep := Core.IntRep.mk signed width
  let result := fun n => if op.wraps then rep.decode (intWord n) else n
  match op with
  | .add | .wrapAdd => return result (a + b)
  | .sub | .wrapSub => return result (a - b)
  | .mul | .wrapMul => return result (a * b)
  | .div | .rem =>
    if b == 0 then failAt path t.toSite "S_CONSTANT" "constant division/remainder requires a nonzero divisor"
    return if op == .div then a.tdiv b else a.tmod b
  | .band => return rep.decode (intWord a &&& intWord b)
  | .bor => return rep.decode (intWord a ||| intWord b)
  | .xor => return rep.decode (intWord a ^^^ intWord b)
  | .shiftL | .shiftR | .wrapShiftL | .wrapShiftR =>
    if !op.wraps && (b < 0 || b >= Int.ofNat width.bits) then
      failAt path t.toSite "S_CONSTANT" s!"constant shift count must be within 0..{width.bits-1}"
    let count := if op.wraps then (b % width.bits).toNat else b.toNat
    let scale := Core.IntegerBounds.pow2 count
    return result (if op == .shiftL || op == .wrapShiftL then a * scale else a / scale)

def evaluate (path : String) (t : Token) (a b : Int) (signed : Bool) (width : Core.IR.WordWidth := .u64) :=
  operation (IntegerOp.parse? t.text) path t a b signed width

end Vive.Surface.IntegerConstant
