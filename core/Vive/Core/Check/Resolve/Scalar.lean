-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Word
import Vive.Core.Check.Operands

/-! Resolve floating arithmetic, packed lanes and direct word primitives. -/
namespace Vive.Core.Check

def resolveScalar (d : OperandScope) (name dst : String) (args : List String) : Result Op := do
  if name == "fp.bits" then
    let [a] := args | throw "fp.bits expects one floating operand"
    let (i,p) ← d.float a
    return .scalar (← d.typed dst .word) (.bits p i)
  let (i,p) ← d.float dst
  let r := fun n => d.typed n (.fp p)
  let instr ← match name, args with
    | "fp.from_bits", [a] => pure (.fromBits p (← d.word a))
    | "fp.of_word", [a] => pure (.ofWord p (← d.word a))
    | "fp.convert", [a] => do
      let (j,q) ← d.float a
      if p == q then throw "fp.convert requires two different precisions"
      pure (.convert q p j)
    | "fp.neg", [a] => pure (.neg p (← r a))
    | "fp.sqrt", [a] => pure (.sqrt p (← r a))
    | "fp.add", [a,b] => pure (.binary p .add (← r a) (← r b))
    | "fp.sub", [a,b] => pure (.binary p .sub (← r a) (← r b))
    | "fp.mul", [a,b] => pure (.binary p .mul (← r a) (← r b))
    | "fp.div", [a,b] => pure (.binary p .div (← r a) (← r b))
    | "fp.fma", [a,b,c] => pure (.fma p (← r a) (← r b) (← r c))
    | _, _ => throw s!"unknown or malformed scalar instruction '{name}'"
  return .scalar i instr

def resolveLane (scope : OperandScope) (target : String) (op : IR.LaneOp)
    (args : List String) : Result Op := do
  let use ← op.arguments args "0" IR.LaneWidth.parse?
  return .bin (.lanes op use.width) (← scope.typed target .word) (← scope.word use.left) (← scope.word use.right)

def resolvePrimitiveWord (next : OpReader) (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let w := d.word
  let dst := fun n => d.typed n .word
  match words with
  | ["set", x, a] => return .set (← dst x) (← w a)
  | ["clz", x, a] => return .countZeros .high (← dst x) (← w a)
  | ["ctz", x, a] => return .countZeros .low (← dst x) (← w a)
  | ["sext", x, a, bits] => return .bin (.ashr (← IR.WordWidth.parseBits bits)) (← dst x) (← w a) (.lit 0)
  | ["sar", x, a, count, bits] => return .bin (.ashr (← IR.WordWidth.parseBits bits)) (← dst x) (← w a) (← w count)
  | ["divmod", q, r, a, b] =>
    if q == r then throw "divmod requires two distinct result slots"
    return .divmod (← dst q) (← dst r) (← w a) (← w b)
  | _ => next p d words

end Vive.Core.Check
