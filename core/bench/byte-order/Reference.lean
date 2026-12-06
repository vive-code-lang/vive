import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def checkPair (p : Checked) (left right : Array UInt8) : IO Unit := do
  let tag : UInt64 := match compare left.toList right.toList with
    | .lt => 0 | .eq => 1 | .gt => 2
  for (name, expected) in [("byte_compare", tag), ("byte_equal", if tag == 1 then 1 else 0)] do
    let (result, views) ← IO.ofExcept <| runHostObserved p name [.bytes ⟨left⟩, .bytes ⟨right⟩]
    unless result.ok && result.fault.isNone && result.word == some expected &&
        result.allocationsAttempted == 0 && views.map ByteArray.data == #[left, right] do
      throw <| IO.userError s!"{name} disagrees for {left} and {right}"

private def checkRows (p : Checked) : IO Unit := do
  let data : Array UInt8 := #[1,2,1,2,1,2,7]
  let cases : List (UInt64 × UInt64 × UInt64 × UInt64 × Option UInt64) :=
    [(0,2,3,2,some 1), (2,4,2,0-2,some 1), (0,3,3,2,some 0),
     (0,1,3,2,some 1), (7,0,9,3,some 1), (5,1,4,0,some 1),
     (0,1,0,1,none), (0,1,8,1,none)]
  for (origin,width,rows,pitch,expected) in cases do
    let args : List HostInput := [.bytes ⟨data⟩, .word origin, .word width, .word rows, .word pitch]
    let (result, views) ← IO.ofExcept <| runHostObserved p "byte_rows_equal" args
    unless result.ok == expected.isSome && result.word == expected &&
        result.fault.isNone && result.allocationsAttempted == 0 && views.map ByteArray.data == #[data] do
      throw <| IO.userError s!"row comparison disagrees at {origin}, {width}, {rows}, {pitch}"

def main (args : List String) : IO Unit := do
  let file := args.head?.getD "std/byte_order.vive"
  let p ← Vive.Compiler.load file
  checkRows p
  for n in [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64] do
    let bytes := (Array.range n).map fun i => ((i * 47 + 131) % 256).toUInt8
    checkPair p bytes bytes
    checkPair p bytes (bytes.push 0)
    checkPair p (bytes.push 0) bytes
    for i in [:n] do
      let lower := bytes.set! i 0x7f
      let upper := bytes.set! i 0x80
      checkPair p lower upper
      checkPair p upper lower
      -- Later bytes would reverse the result if the comparison skipped the first difference.
      checkPair p (lower.push 0xff) (upper.push 0)
  IO.println "Byte order matched List UInt8 order at every tested mismatch and prefix."
