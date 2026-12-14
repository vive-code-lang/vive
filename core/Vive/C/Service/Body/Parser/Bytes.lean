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
open Read (after skip target number next)

open Scalar (Expr)

def octets (quoted : String) : Option (Array UInt8) := do
  let '"' :: text := quoted.toList | none
  let (bytes,[]) ← Octal.readBody text | none
  return bytes.toArray

theorem octets_written (data : Array UInt8) : octets (Octal.literal data) = some data := by
  rw [Octal.literal_eq]
  have decoded := Octal.readBody_iff.mpr (Octal.written (rest := []) data.toList)
  simp [octets,decoded]

def byteInitializer : Parse (Array UInt8) := do
  let .symbol quoted ← after "= { (const uint8_t *)" next | failure
  let n ← after "," number
  let some data := octets quoted | failure
  guard (n == data.size)
  skip "};"
  return data

private def byteView (vs : Vars) (p : Scalar.Place) : Option Nat :=
  (vs.id? p).filter fun i => vs.type? i == some .text

private def check (vs : Vars) : Parse (Nat × Expr × String) := do
  let .binary .lt index (.load (.outer (.field view "len"))) ← after "if (!(" expression | failure
  let some src := byteView vs view | failure
  return (src,index,← target "))")

def byteAccess (vs : Vars) : Parse Last := do
  let bound ← optional (check vs)
  let dst ← slot vs
  guard (vs.type? dst == some .word)
  let .field view member ← after "=" Mapped.Body.Parser.place | failure
  let some src := byteView vs view | failure
  if member == "len" then
    guard bound.isNone
    return .bytes (.length src dst (← target ";"))
  guard (member == "data")
  let index ← after "[" expression
  let yes ← target "];"
  if let some (view,i,no) := bound then
    guard (view == src && i == index)
    return .bytes (.load src dst index yes (some no))
  return .bytes (.load src dst index yes none)

end Vive.C.Service.Body.Parser
