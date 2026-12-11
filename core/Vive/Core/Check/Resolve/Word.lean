-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.WordOpcodes
import Vive.Core.Check.Operands

/-! Resolve word arithmetic, comparisons and selects. -/
namespace Vive.Core.Check

def resolveWordOp (d : OperandScope) (words : List String) : Result Op := do
  let w := d.word
  let dst := fun n => d.typed n .word
  match words with
  | ["select.nz", x, test, yes, no] =>
    return .select .eq (← dst x) (← w test) (.lit 0) (← w no) (← w yes)
  | [fn, x, a, b, yes, no] =>
    let ["select", cmp] := fn.splitOn "." | malformedInstruction words
    let some op := wordCmp cmp | malformedInstruction words
    return .select op (← dst x) (← w a) (← w b) (← w yes) (← w no)
  | [fn, x, a, b] =>
    let some op := wordBin fn | malformedInstruction words
    return .bin op (← dst x) (← w a) (← w b)
  | [fn, a, b] =>
    let some op := wordCmp fn | malformedInstruction words
    return .cmp op (← w a) (← w b)
  | _ => malformedInstruction words

def resolvePrimitiveWord (d : OperandScope) (words : List String) : Result Op := do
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
  | _ => resolveWordOp d words

end Vive.Core.Check
