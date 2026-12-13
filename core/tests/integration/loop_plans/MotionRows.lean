import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline
import Vive.Core.Reference.Machine

open Vive.Core Vive.Core.Reference

/-- Supply the complete observed call result to the C and Rust host driver. -/
def LoopPlanCases.motionRows (path : String) : IO Unit := do
  let program ← Vive.Compiler.load path
  let root := "observe_all"
  let p ← IO.ofExcept (program.entry root)
  let (graph,names) ← IO.ofExcept (program.reachableNamed root)
  let compiled ← IO.ofExcept (Optimizer.run graph root)
  for name in ["chase","peeled",root] do
    let some symbol := InstanceNames.symbolOf names ⟨name,[]⟩ | throw (IO.userError name)
    let some w := compiled.procedures.find? (·.proc.decl.name == symbol) | throw (IO.userError name)
    unless w.loops.offers.any (fun o => o.implementation matches .ordered (.motion ..)) do
      throw (IO.userError s!"{name} has no uncounted motion plan")
  let cases : List (List Nat) := [[],[255],[254],[1,255],[1,2,3,4,255],[1,2,3,254],[1,2,7]]
  for bytes in cases do
    let mem : Memory := {regions := #[ByteArray.mk (bytes.map Nat.toUInt8).toArray]}
    let payload := if bytes.isEmpty then "-" else String.intercalate "," (bytes.map toString)
    for start in [0,1,2,7,254,255] do
      for x in ([0,1,123,UInt64.ofNat (UInt64.size-2)] : List UInt64) do
        for y in ([0,9,UInt64.ofNat (UInt64.size-1)] : List UInt64) do
          for mode in ([0,1,2] : List UInt64) do
            let inputs : Slots := #[some (.byteView ⟨0,0,bytes.length⟩),some (.word start),
              some (.word x),some (.word y),some (.word mode),none,none,none]
            let (finish,_) ← IO.ofExcept (Machine.exec program {} 300 (Machine.frame p inputs) [] mem)
            let .returned true slots := finish | throw (IO.userError "observation failed")
            let [status,last,value] ← IO.ofExcept ([5,6,7].mapM fun i => readArg slots (.reg i)) |
              throw (IO.userError "missing observation")
            IO.println s!"{payload} {start} {x} {y} {mode} {status} {last} {value}"
