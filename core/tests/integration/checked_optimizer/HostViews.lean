import Vive.Compiler.Load
import Vive.Core.Native
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline
import Vive.Core.Run

open Vive.Core

private def run (graph : Checked) (name : String) (inputs : List HostInput) (expected : Option UInt64) : IO Unit := do
  let (report,_) ← IO.ofExcept (runHostObserved graph name inputs)
  unless report.fault.isNone && report.ok == expected.isSome && report.word == expected do
    throw (IO.userError s!"{name}: {repr report}, expected {expected}")

def main (args : List String) : IO Unit := do
  let [path,output] := args | throw (IO.userError "expected fixture and bare worker path")
  let graph ← Vive.Compiler.load path
  let bare ← IO.ofExcept (Native.Lowering.prepare graph "observe_field" "bare_" false (boundary := .bare))
  let unit ← IO.ofExcept bare.render
  let symbol := bare.toModule.symbol "observe_field"
  IO.FS.writeFile output (unit.render ++ s!"#define bare_observe_field {symbol}\n")
  for (name,guarded) in [("guarded",true),("dynamic",false)] do
    let plan ← IO.ofExcept (Optimizer.run (← IO.ofExcept (graph.reachable name)) name)
    let some worker := plan.procedures.find? (·.proc.decl.name == name) | throw (IO.userError name)
    let accesses := worker.proc.code.toList.zipIdx.filterMap fun (i,pc) =>
      if i matches .step (.host (.get ..)) .. then some (worker.inBounds pc) else none
    unless accesses == [guarded] do throw (IO.userError s!"{name}: bounds decisions {accesses}")
    let rows := ([9, 41] : List UInt64).map fun v => HostInput.record "Point" [.word v]
    for (i,expected) in [(0,some 9),(1,some 41),(2,none),(UInt64.ofNat (2^64-1),none)] do
      run graph name [.slice rows,.word i] (expected.map fun n => if guarded then n+1 else n)
    run graph name [.slice [],.word 0] none
  run graph "stored" [.record "Point" [.word 41]] (some 41)
  run graph "observe_status" [.word 0] (some 7)
  run graph "observe_status" [.word 8] (some 17)
