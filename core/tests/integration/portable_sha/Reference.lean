import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [file, family] := args | throw (IO.userError "expected source and family")
  let p ← Vive.Compiler.load file
  let sha1 := family == "sha1"
  let sizes := if sha1 then [0,1,16,20,27,28,63,91,92,93,127,257] else [0,1,16,31,32,63,95,103,104,105,127,257]
  for seed in [0,71] do
    for size in sizes do
      let input : ByteArray := ⟨(List.range size |>.map fun i => (seed+17*i).toUInt8).toArray⟩
      let (result, memory) ← IO.ofExcept (runHostObserved p "run_block" [.mutbytes input])
      if result.fault.isSome then throw (IO.userError s!"unexpected reference fault: {result.fault}")
      let [region] := memory.toList | throw (IO.userError "expected one byte region")
      let bytes := String.intercalate "," (region.data.toList.map toString)
      IO.println s!"{seed} {size} {result.ok} {bytes}"
