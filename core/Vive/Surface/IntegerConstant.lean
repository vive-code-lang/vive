-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.IntegerOp
import Vive.Surface.Token

namespace Vive.Surface.IntegerConstant

private def word (x : Int) : UInt64 := (x % (2^64 : Int)).toNat.toUInt64

private def interpret (n : UInt64) (signed : Bool) : Int :=
  if signed && n.toNat >= 2^63 then Int.ofNat n.toNat - 2^64 else Int.ofNat n.toNat

def evaluate (path : String) (t : Token) (a b : Int) (signed : Bool) (width : Nat := 64) : Except String Int := do
  let truth := fun v : Bool => if v then (1 : Int) else 0
  let bits := fun (v : UInt64) => interpret v signed
  let some op := IntegerOp.parse? t.text |
    match t.text with
    | "<" => return truth (a<b) | ">" => return truth (a>b)
    | "<=" => return truth (a<=b) | ">=" => return truth (a>=b)
    | "==" => return truth (a==b) | "!=" => return truth (a != b)
    | "&&" => return truth (a != 0 && b != 0)
    | "||" => return truth (a != 0 || b != 0)
    | _ => failAt path t.toSite "S_CONSTANT" "expected an integer operator"
  match op with
  | .add => return a+b | .sub => return a-b | .mul => return a*b
  | .wrapAdd => return bits (word a + word b)
  | .wrapSub => return bits (word a - word b)
  | .wrapMul => return bits (word a * word b)
  | .div | .rem =>
    if b == 0 then failAt path t.toSite "S_CONSTANT" "constant division/remainder requires a nonzero divisor"
    return if op == .div then Int.tdiv a b else a-b*(Int.tdiv a b)
  | .band => return bits (word a &&& word b)
  | .bor => return bits (word a ||| word b)
  | .xor => return bits (word a ^^^ word b)
  | .wrapShiftL => return bits (word a <<< word b)
  | .wrapShiftR => return bits (word a >>> word b)
  | .shiftL | .shiftR =>
    if b < 0 || b >= Int.ofNat width then
      failAt path t.toSite "S_CONSTANT" s!"constant shift count must be within 0..{width-1}"
    if op == .shiftL then
      if a > Int.ofNat ((UInt64.size-1) >>> b.toNat) then failAt path t.toSite "S_CONSTANT" "constant left shift loses unsigned word bits"
      return a*2^b.toNat
    return a / 2^b.toNat

end Vive.Surface.IntegerConstant
