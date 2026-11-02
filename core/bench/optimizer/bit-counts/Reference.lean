import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

private def checkOutputs (p : Checked) (name : String) (args expected : List Nat) : IO Unit := do
  let (r,_) ← IO.ofExcept (runHostObserved p name (args.map fun n => .word n.toUInt64))
  unless r.fault.isNone && r.ok && r.outputs.map (·.2.toNat) == expected do
    throw (IO.userError s!"{name} {args}: {repr r}")

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected a source program and cases")
  let p ← Vive.Compiler.load source
  let mut total := 0
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let some [x,hi,lo,seed,full,partialCount,parity] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError line)
    checkOutputs p "count_ends" [x] [hi,lo]
    checkOutputs p "shift_frame" [x,seed] [full,0]
    checkOutputs p "jump_into_loop" [x,seed,0] [full,0]
    checkOutputs p "jump_into_loop" [x,seed,1] [partialCount,0]
    checkOutputs p "observable_steps" [x] [64-hi,parity]
    total := total + 1
  IO.println s!"Core matched five procedure executions on each of {total} distinct inputs"
