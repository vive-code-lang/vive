-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Templates
import Vive.C.Octal
import Vive.C.Storage.Parser.Block

/-!
Read a fixed-width octal C literal and its descriptor length, and
resolve the operands of length and load instructions. The guard must
test the same descriptor and index as the subsequent read.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Read (after skip target number next)

open Scalar (Expr)

@[inline] def foldLiteral (emit : σ → UInt8 → σ) (acc : σ) (quoted : String) : Option σ := do
  let '"' :: text := quoted.toList | none
  let (data,[]) ← Octal.foldBody emit acc text | none
  return data

def octets := foldLiteral Array.push #[]

theorem octets_written (data : Array UInt8) : octets (Octal.literal data) = some data := by
  rw [Octal.literal_eq]
  simp [-Array.foldl_toList,octets,foldLiteral,(Octal.written (rest := []) data.toList).fold,List.foldl_push]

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

private def readByte (vs : Vars) (dst : Nat) (bound : Option (Nat × Expr × String)) : Parse Last := do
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

/-- A byte descriptor assignment uses C storage semantics. Scalar labels
    in the same worker keep their arithmetic and intrinsic readers. -/
def byteAccess (vs : Vars) : Parse Last := fun ts => do
  let (bound,rest) ← optional (check vs) ts
  let (dst,rest) ← slot vs rest
  match vs.type? dst with
  | some .word => readByte vs dst bound rest
  | some .text => do
    let (body,rest) ← Storage.Parser.block ts
    return (.structured body,rest)
  | _ => none

end Vive.C.Service.Body.Parser
