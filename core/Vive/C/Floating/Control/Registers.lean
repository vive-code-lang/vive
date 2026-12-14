-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Control.Tokens

/-!
# Register reads in the IEEE admission helpers

The save reader recognizes AArch64's FPCR read and the RISC-V
rounding-mode CSR read into the returned object. It checks that
the chosen register width agrees with the helper's control type.
The x87 reader follows the no-wait control-word read through its
memory output, unconditional jump and returned variable. The C
predicate applies its argument mask to that returned register value
and compares the result against the parsed constant.

The model takes the effects of the named register instructions
and the C compiler's inline-assembly interface as target facts.
-/

namespace Vive.C.Floating.Control

open Header (Source)
open Scalar (Token Tokens)

inductive Read where
  | fpcr | frm
  deriving DecidableEq

private def quoted? (s : String) : Option String := do
  guard (s.startsWith "\"" && s.endsWith "\"")
  return (s.drop 1).dropRight 1

private def readTemplate : Tokens → String × Tokens
  | ts@(.name name :: rest) =>
    match quoted? name with
    | some s => let (tail, ts) := readTemplate rest; (s ++ tail, ts)
    | none => ("", ts)
  | ts => ("", ts)

private def typedef (src : Source) (ty : String) :=
  src.lines.any fun line =>
    line.startsWith "typedef" && tokens src line == some [.name "typedef", .name ty, .name "vv_ieee_control", .symbol ";"]

open Vive.C.Read

private def landing (ins : String) : Vive.C.Read Unit := do
  let dest ← after ") : : :" named
  guard (Scalar.Lexer.identifier dest && ins == "fnstcw %0\\n\\tjmp %l[" ++ dest ++ "]")
  equal (after ");" named) dest
  skip ":"

/-- Both helpers return the same object named by the assembly output.
    The control-word read also jumps to its declared return label. -/
private def assembly (jump : Bool) : Vive.C.Read (String × String) := do
  let ty ← named
  let id ← named
  guard (Scalar.Lexer.identifier id)
  if jump then skip "; __asm__ goto (" else skip "; __asm__ volatile ("
  let (ins,rest) := readTemplate (← get)
  set rest
  equal (after ":" named) (if jump then "\"=m\"" else "\"=r\"")
  equal (after "(" named) id
  if jump then landing ins else skip "));"
  equal (after "return" named) id
  skip ";"
  return (ty,ins)

def readSave (src : Source) : Option Read := do
  let (ty,ins) ← complete (assembly false) (← emptyParams src "vv_ieee_save" "vv_ieee_control")
  guard (typedef src ty)
  match ty,ins with
  | "uint64_t","mrs %0, fpcr" => return .fpcr
  | "unsigned","frrm %0" => return .frm
  | _,_ => none

def readX87 (src : Source) : Option Nat := do
  let ("uint16_t",_) ← complete (assembly true) (← emptyParams src "vv_ieee_cw" "uint16_t") | none
  let ts ← body src "vv_ieee_x87" "bool" [.name "uint16_t",.name "mask"]
  let value ← complete (after "return (vv_ieee_cw() & mask) ==" number <* skip ";") ts
  guard (value < 2^16)
  return value

end Vive.C.Floating.Control
