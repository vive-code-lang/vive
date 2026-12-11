-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Model
import Std.Data.HashMap.Basic

namespace Vive.Core.IR

def LaneWidth.parse? : String → Option LaneWidth
  | "8" => some .b8 | "16" => some .b16 | "32" => some .b32
  | _ => none

def LaneOp.spelling (op : LaneOp) : String := "lane." ++ op.name

def LaneOp.all : List LaneOp := [.add,.sub,.mul,.addSat,.subSat,.min,.max,.absdiff,.avg,
  .avgUp,.shl,.shr,.splat,.widenLo,.widenHi,.pack,.sum,.dot]

def LaneOp.bySpelling := Std.HashMap.ofList (LaneOp.all.map fun op => (op.spelling, op))

def LaneOp.parse? (name : String) : Option LaneOp := LaneOp.bySpelling[name]?

/-- A packed call takes one or two data operands followed by its width. -/
def LaneOp.arity (op : LaneOp) := if op.unary then 2 else 3

structure LaneArgs (α : Type) where
  width : LaneWidth
  left : α
  right : α

/-- Extract the width and the ordered data operands of a packed call.
    The static width is last. Unary operations use zero as their second
    binary operand in the allocated graph. -/
def LaneOp.arguments (op : LaneOp) (args : List α) (zero : α) (width? : α → Option LaneWidth) :
    Except String (LaneArgs α) := do
  let (a, b, bits) ← match op.unary, args with
    | true, [a, bits] => pure (a, zero, bits)
    | false, [a, b, bits] => pure (a, b, bits)
    | _, _ => throw s!"wrong operand count for {op.spelling}"
  let some width := width? bits | throw "expected a static lane width of 8, 16 or 32"
  return ⟨width, a, b⟩

end Vive.Core.IR
