-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

namespace Vive.Surface.IntegerConstant

private def word (x : Int) : UInt64 := (x % (2^64 : Int)).toNat.toUInt64

private def interpret (n : UInt64) (signed : Bool) : Int :=
  if signed && n.toNat >= 2^63 then Int.ofNat n.toNat - 2^64 else Int.ofNat n.toNat

def evaluate (path : String) (t : Token) (a b : Int) (signed : Bool) : Except String Int := do
  let truth := fun v : Bool => if v then (1 : Int) else 0
  let bits := fun (v : UInt64) => interpret v signed
  match t.text with
  | "+" => return a+b | "-" => return a-b | "*" => return a*b
  | "+%" => return bits (word a + word b)
  | "-%" => return bits (word a - word b)
  | "*%" => return bits (word a * word b)
  | "/" | "%" =>
    if b == 0 then failAt path t.toSite "S_CONSTANT" "constant division/remainder requires a nonzero divisor"
    return if t.text == "/" then Int.tdiv a b else a-b*(Int.tdiv a b)
  | "&" => return bits (word a &&& word b)
  | "|" => return bits (word a ||| word b)
  | "^" => return bits (word a ^^^ word b)
  | "<<%" => return bits (word a <<< word b)
  | ">>%" => return bits (word a >>> word b)
  | "<<" | ">>" =>
    if b < 0 || b >= 64 then failAt path t.toSite "S_CONSTANT" "constant shift count must be within 0..63"
    if t.text == "<<" then
      if a > Int.ofNat ((UInt64.size-1) >>> b.toNat) then failAt path t.toSite "S_CONSTANT" "constant left shift loses unsigned word bits"
      return a*2^b.toNat
    return a / 2^b.toNat
  | "<" => return truth (a<b) | ">" => return truth (a>b)
  | "<=" => return truth (a<=b) | ">=" => return truth (a>=b)
  | "==" => return truth (a==b) | "!=" => return truth (a != b)
  | "&&" => return truth (a != 0 && b != 0)
  | "||" => return truth (a != 0 || b != 0)
  | _ => failAt path t.toSite "S_CONSTANT" "expected an integer operator"

end Vive.Surface.IntegerConstant
