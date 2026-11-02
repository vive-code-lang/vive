import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected an EBML module and cases")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let some [x,bits] := (row.splitOn " ").mapM String.toNat? | throw (IO.userError row)
    let (r,_) ← IO.ofExcept (runHostObserved p "ebml_float_bits" [.word x.toUInt64])
    unless r.fault.isNone && r.ok && r.word.map UInt64.toNat == some bits do
      throw (IO.userError row)
    count := count + 1
  IO.println s!"Core matched {count} exact EBML binary64 encodings"
