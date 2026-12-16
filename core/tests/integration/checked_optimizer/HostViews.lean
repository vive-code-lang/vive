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

private def bareWorker (graph : Checked) (name : String) (inputs : Option InputPlan := none) : IO String := do
  let bare ← IO.ofExcept (Native.Lowering.prepare graph name (name ++ "_") false (boundary := .bare) (inputs := inputs))
  let unit ← IO.ofExcept bare.render
  let symbol := bare.toModule.symbol name
  return unit.render ++ s!"#define bare_{name} {symbol}\n"

def main (args : List String) : IO Unit := do
  let [path,output] := args | throw (IO.userError "expected fixture and bare worker path")
  let graph ← Vive.Compiler.load path
  let field ← bareWorker graph "observe_field"
  -- Pass the destination descriptor by address and the other two inputs by value.
  let cells ← bareWorker graph "fill_cells" (some (({} : InputPlan).insert "fill_cells" [1, 2]))
  let mut code := field ++ cells
  for name in ["copy_cells", "increment_cells"] do
    code := code ++ (← bareWorker graph name (some (({} : InputPlan).insert name [2])))
  IO.FS.writeFile output code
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
  let point := fun n => HostInput.record "Point" [.word n]
  let samples := HostInput.record "Samples" [point 23,.slice [point 19]]
  run graph "tagged_points" [samples] (some 19)
  run graph "inline_point" [samples] (some 0)
  run graph "sample_at" [samples,.word 0] (some 42)
  run graph "sample_at" [samples,.word 1] none
  run graph "stored" [point 41] (some 41)
  run graph "observe_status" [.word 0] (some 7)
  run graph "observe_status" [.word 8] (some 17)
  let quote := HostInput.record "Quote" [.slice [.text "small",.text "large"],.word 12]
  run graph "price" [quote,.word 1,.text "large"] (some 12)
  run graph "price" [quote,.word 0,.text "large"] none
  run graph "price" [quote,.word 2,.text "large"] none
