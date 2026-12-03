-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Control.Tokens

/-!
# Register reads in the IEEE admission helpers

The save reader recognizes AArch64's FPCR read and the RISC-V
rounding-mode CSR read into the returned object. It checks that
the chosen register width agrees with the helper's control type.
The x87 reader recognizes the no-wait control-word read, mask
operation and conditional jump. Both assembler dialects must
compare against the same immediate. The bindings, clobber and
refusal label are parsed along with the instruction template.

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

private def comparison (text : String) : Option Nat := do
  let start := "cmp{w $"
  guard (text.startsWith start && text.endsWith "}")
  let [att, intel] := ((text.drop start.length).dropRight 1).splitOn ",%[bits]| %[bits]," | none
  let value ← natural? att
  guard (natural? intel == some value && value < 2^16)
  return value

private def instructions (text : String) : Option Nat := do
  let ["fnstcw %[cw]", "mov{w %[cw],%[bits]| %[bits],%[cw]}",
    "and{w %[mask],%[bits]| %[bits],%[mask]}", cmp, "jne %l[refused]"] := text.splitOn "\\n\\t" | none
  comparison cmp

private def binding (label constraint : String) : Tokens → Option Tokens
  | .symbol "[" :: .name name :: .symbol "]" :: .name mode :: .symbol "(" :: .name value :: .symbol ")" :: tail => do
    guard (name == label && value == label && quoted? mode == some constraint)
    return tail
  | _ => none

private def outputs (ts : Tokens) : Option Unit := do
  let .symbol ":" :: ts := ts | none
  let .symbol "," :: ts ← binding "cw" "=m" ts | none
  let .symbol ":" :: ts ← binding "bits" "=&r" ts | none
  let .symbol ":" :: ts ← binding "mask" "ir" ts | none
  let [.name "\"cc\"", .symbol ":", .name "refused", .symbol ")", .symbol ";", .name "return", .name "true",
       .symbol ";", .name "refused", .symbol ":", .name "return", .name "false", .symbol ";"] := ts | none
  return ()

def readX87 (src : Source) : Option Nat := do
  let start ← body src "vv_ieee_x87" "bool" [.name "uint16_t", .name "mask"]
  let .name "uint16_t" :: .name "cw" :: .symbol ";" :: .name "uint16_t" :: .name "bits" :: .symbol ";" ::
    .name "__asm__" :: .name "goto" :: .symbol "(" :: rest := start | none
  let (asm, rest) := readTemplate rest
  outputs rest
  instructions asm

end Vive.C.Floating.Control
