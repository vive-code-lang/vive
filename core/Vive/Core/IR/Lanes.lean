-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.IR

/-- A word contains equally sized unsigned fields in increasing bit order. -/
inductive LaneWidth where
  | b8 | b16 | b32
  deriving Repr, Inhabited, BEq

def LaneWidth.bits : LaneWidth → Nat
  | .b8 => 8 | .b16 => 16 | .b32 => 32

def LaneWidth.parse? : String → Option LaneWidth
  | "8" => some .b8 | "16" => some .b16 | "32" => some .b32
  | _ => none

inductive LaneOp where
  | add | sub | mul | addSat | subSat | min | max | absdiff | avg | avgUp
  | shl | shr | splat | widenLo | widenHi | pack | sum | dot
  deriving Repr, Inhabited, BEq

def LaneOp.name : LaneOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .addSat => "add_sat" | .subSat => "sub_sat"
  | .min => "min" | .max => "max" | .absdiff => "absdiff"
  | .avg => "avg" | .avgUp => "avg_up"
  | .shl => "shl" | .shr => "shr" | .splat => "splat"
  | .widenLo => "widen_lo" | .widenHi => "widen_hi" | .pack => "pack"
  | .sum => "reduce_add" | .dot => "dot"

def LaneOp.parse? (name : String) : Option LaneOp := do
  guard (name.startsWith "lane.")
  let suffix := name.drop 5
  let ops : List LaneOp := [.add,.sub,.mul,.addSat,.subSat,.min,.max,.absdiff,.avg,
    .avgUp,.shl,.shr,.splat,.widenLo,.widenHi,.pack,.sum,.dot]
  ops.find? fun op => op.name == suffix

def LaneOp.unary : LaneOp → Bool
  | .splat | .widenLo | .widenHi | .sum => true
  | _ => false

/-- The element width describes the narrow side of both widening and packing.
    Reduction sums use the whole wrapping word, including every product bit. -/
def LaneOp.eval (op : LaneOp) (width : LaneWidth) (a b : UInt64) : UInt64 := Id.run do
  let bits := width.bits
  let count := 64 / bits
  let mask := (1 <<< bits.toUInt64) - 1
  let field := fun (x : UInt64) (i : Nat) => (x >>> (i * bits).toUInt64) &&& mask
  let mut result := 0
  for i in [:count] do
    let x := field a i
    let y := field b i
    let v := match op with
      | .add => x + y | .sub => x - y | .mul => x * y
      | .addSat => Min.min mask (x + y)
      | .subSat => if x < y then 0 else x - y
      | .min => Min.min x y | .max => Max.max x y
      | .absdiff => if x < y then y - x else x - y
      | .avg => (x + y) >>> 1 | .avgUp => (x + y + 1) >>> 1
      | .shl => x <<< (b % bits.toUInt64) | .shr => x >>> (b % bits.toUInt64)
      | .splat => a
      | .widenLo => if i % 2 == 0 then field a (i / 2) else 0
      | .widenHi => if i % 2 == 0 then field a ((i + count) / 2) else 0
      | .pack => if i < count / 2 then field a (2*i) else field b (2*i-count)
      | .sum => x | .dot => x * y
    if op == .sum || op == .dot then result := result + v
    else result := result ||| ((v &&& mask) <<< (i * bits).toUInt64)
  return result

end Vive.Core.IR
