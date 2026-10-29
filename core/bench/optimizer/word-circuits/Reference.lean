import Vive.Values.Run
import Vive.Std.Sha256

open Vive.Values

def main (args : List String) : IO Unit := do
  let [file, worker] := args | throw (IO.userError "expected source and worker")
  let p ← IO.ofExcept <| check (← readProgram file)
  let proc ← IO.ofExcept (Reference.Machine.findProc p worker)
  let first := (Vive.Std.Sha256.find? p proc).bind (·[0]?)
  IO.println <| first.elim "scalar" toString
  for seed in [0,71] do
    for size in [0,1,16,31,32,63,95,103,104,105,127,257] do
      let input : ByteArray := ⟨(List.range size |>.map fun i => (seed+17*i).toUInt8).toArray⟩
      let (result, memory) ← IO.ofExcept (runHostObserved p "run_block" [.mutbytes input])
      if result.fault.isSome then throw (IO.userError s!"unexpected reference fault: {result.fault}")
      let [region] := memory.toList | throw (IO.userError "expected one byte region")
      let bytes := String.intercalate "," (region.data.toList.map toString)
      IO.println s!"{seed} {size} {result.ok} {bytes}"
