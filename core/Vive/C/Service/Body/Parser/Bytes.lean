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

theorem octets_written (data : Array UInt8) : octets (Octal.literal data) = some data := by
  rw [Octal.literal_eq]
  have decoded := Octal.readBody_iff.mpr (Octal.written (rest := []) data.toList)
  simp [octets,decoded]

def byteInitializer : Parse (Array UInt8) := fun ts => do
  let ts ← consume "= { (const uint8_t *)" ts
  let .symbol quoted :: .symbol "," :: .number n :: ts := ts | none
  let data ← octets quoted
  guard (n == data.size)
  return (data,← consume "};" ts)

private def byteView (vs : Vars) (p : Scalar.Place) : Option Nat :=
  (vs.id? p).filter fun i => vs.type? i == some .text

private def check (vs : Vars) : Parse (Nat × Expr × String) := fun ts => do
  let (.binary .lt index (.load (.outer (.field view "len"))),ts) ← expression (← consume "if (!(" ts) | none
  let src ← byteView vs view
  let (no,tail) ← jump (← consume "))" ts)
  return ((src,index,no),tail)

def byteAccess (vs : Vars) : Parse Last := fun ts => do
  let (bound,ts) := match check vs ts with
    | some (guard_,ts) => (some guard_,ts)
    | none => (none,ts)
  let (dst,ts) ← slot vs ts
  guard (vs.type? dst == some .word)
  let (.field view member,ts) ← Mapped.Body.Parser.place (← consume "=" ts) | none
  let src ← byteView vs view
  if member == "len" then
    guard bound.isNone
    let (next,tail) ← jump (← consume ";" ts)
    return (.bytes (.length src dst next),tail)
  guard (member == "data")
  let (index,ts) ← expression (← consume "[" ts)
  let (yes,tail) ← jump (← consume "];" ts)
  let no ← match bound with
    | some (view,i,n) => do
      guard (view == src && i == index)
      pure (some n)
    | none => pure none
  return (.bytes (.load src dst index yes no),tail)

end Vive.C.Service.Body.Parser
