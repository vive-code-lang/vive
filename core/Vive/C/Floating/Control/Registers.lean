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

def readSave (src : Source) : Option Read := do
  let .name ty :: .name id :: .symbol ";" :: .name "__asm__" :: .name "volatile" :: .symbol "(" :: rest ←
    emptyParams src "vv_ieee_save" "vv_ieee_control" | none
  let (ins, rest) := readTemplate rest
  let [.symbol ":", .name "\"=r\"", .symbol "(", .name obj, .symbol ")", .symbol ")", .symbol ";",
      .name "return", .name value, .symbol ";"] := rest | none
  guard (Scalar.Lexer.identifier id && id == obj && value == id && typedef src ty)
  match ty, ins with
  | "uint64_t", "mrs %0, fpcr" => return .fpcr
  | "unsigned", "frrm %0" => return .frm
  | _, _ => none

private def controlWord (src : Source) : Option Unit := do
  let .name "uint16_t" :: .name var :: .symbol ";" :: .name "__asm__" :: .name "goto" :: .symbol "(" :: rest ←
    emptyParams src "vv_ieee_cw" "uint16_t" | none
  let (ins,rest) := readTemplate rest
  let [.symbol ":", .name "\"=m\"", .symbol "(", .name output, .symbol ")", .symbol ":", .symbol ":", .symbol ":",
      .name dest, .symbol ")", .symbol ";", .name label, .symbol ":", .name "return", .name value, .symbol ";"] := rest | none
  guard (Scalar.Lexer.identifier var && var == output && var == value)
  guard (Scalar.Lexer.identifier dest && dest == label)
  guard (ins == "fnstcw %0\\n\\tjmp %l[" ++ label ++ "]")

def readX87 (src : Source) : Option Nat := do
  controlWord src
  let [.name "return", .symbol "(", .name "vv_ieee_cw", .symbol "(", .symbol ")", .symbol "&", .name "mask",
      .symbol ")", .symbol "==", .number value, .symbol ";"] ←
    body src "vv_ieee_x87" "bool" [.name "uint16_t", .name "mask"] | none
  guard (value < 2^16)
  return value

end Vive.C.Floating.Control
