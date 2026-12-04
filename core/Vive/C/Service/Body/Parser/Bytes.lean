-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Templates
import Vive.C.Octal

/-!
Read a fixed-width octal C literal and its descriptor length, and
resolve the operands of length and load instructions. The guard must
test the same descriptor and index as the subsequent read.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)

open Scalar (Expr)
open Scalar.Parser (jump)

def octets (quoted : String) : Option (Array UInt8) := do
  let '"' :: text := quoted.toList | none
  let (bytes,[]) ← Octal.readBody text | none
  return bytes.toArray

theorem octets_written (data : Array UInt8) :
    octets ("\"" ++ String.mk (data.toList.flatMap Octal.escape) ++ "\"") = some data := by
  have decoded := Octal.readBody_iff.mpr (Octal.written (rest := []) data.toList)
  simp [octets,decoded]

def byteInitializer : Parse (Array UInt8) := fun ts => do
  let ts ← consume "= { (const uint8_t *)" ts
  let .symbol quoted :: .symbol "," :: .number n :: ts := ts | none
  let data ← octets quoted
  guard (n == data.size)
  return (data,← consume "};" ts)

private def byteSlot (vs : Vars) : Parse Nat := fun ts => do
  let operand := ts.takeWhile (· != .symbol ".")
  let (i,[]) ← slot vs operand | none
  guard (vs.type? i == some .text)
  return (i,ts.drop operand.length)

private def check (vs : Vars) : Parse (Nat × Expr × String) := fun ts => do
  let ts ← consume "if (!(" ts
  let operand := ts.takeWhile (· != .symbol "<")
  let (index,[]) ← expression operand | none
  let (src,ts) ← byteSlot vs (← consume "<" (ts.drop operand.length))
  let (no,tail) ← jump (← consume ".len))" ts)
  return ((src,index,no),tail)

def byteAccess (vs : Vars) : Parse Last := fun ts => do
  let (bound,ts) := match check vs ts with
    | some (guard_,ts) => (some guard_,ts)
    | none => (none,ts)
  let (dst,ts) ← slot vs ts
  guard (vs.type? dst == some .word)
  let (src,ts) ← byteSlot vs (← consume "=" ts)
  if let some rest := consume ".len;" ts then
    guard bound.isNone
    let (next,tail) ← jump rest
    return (.bytes (.length src dst next),tail)
  let (index,ts) ← expression (← consume ".data[" ts)
  let (yes,tail) ← jump (← consume "];" ts)
  let no ← match bound with
    | some (view,i,n) => do
      guard (view == src && i == index)
      pure (some n)
    | none => pure none
  return (.bytes (.load src dst index yes no),tail)

end Vive.C.Service.Body.Parser
