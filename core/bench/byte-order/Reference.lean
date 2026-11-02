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

def main (args : List String) : IO Unit := do
  let file := args.head?.getD "std/byte_order.vive"
  let p ← Vive.Compiler.load file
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
