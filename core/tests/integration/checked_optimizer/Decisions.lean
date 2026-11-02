import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline
import Vive.Core.Run

open Vive.Core

@[noinline] private def bounds (source : Checked) (name : String) : Result (List Bool) := do
  let graph ← lowerKeys source name
  let compiled ← Optimizer.run graph name
  let some worker := compiled.procedures.find? (·.proc.decl.name == name) | throw name
  return worker.proc.code.toList.zipIdx.filterMap fun (ins,pc) =>
    (Optimizer.Access.atInstr ins).map fun _ => worker.inBounds pc

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a Core fixture")
  let source ← Vive.Compiler.load path
  for (name,wanted) in [("kept",[true]), ("retained",[true]), ("changed",[false]), ("joined",[false,false]),
                        ("widths",[false,true,true,false]), ("owner_reads",[false,true]), ("record_margin",[false,true]),
                        ("record_field",[true,true,true])] do
    let decisions ← IO.ofExcept (bounds source name)
    unless decisions == wanted do throw (IO.userError s!"{name}: {decisions}, expected {wanted}")
