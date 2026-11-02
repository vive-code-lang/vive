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
                        ("record_field",[true,true,true]), ("record_copy_join",[true]), ("record_mixed_join",[false]), ("copied_call",[false,false]), ("chained_field",[true]), ("register_guard",[true]), ("weakening_loop",[false])] do
    let decisions ← IO.ofExcept (bounds source name)
    unless decisions == wanted do throw (IO.userError s!"{name}: {decisions}, expected {wanted}")
  for name in ["selected_copies", "joined_literals"] do
    let graph ← IO.ofExcept (lowerKeys source name)
    let compiled ← IO.ofExcept (Optimizer.run graph name)
    let some worker := compiled.procedures.find? (·.proc.decl.name == name) | throw (IO.userError name)
    let compares := worker.proc.code.filter fun i => i matches .step (.cmp ..) ..
    unless compares.size == 1 do throw (IO.userError s!"{name}: joined equal words still compared")
  let some p := source.findProc? "word_distance" | throw (IO.userError "word_distance")
  let some pc := p.code.findIdx? (fun i => i matches .ret true) | throw (IO.userError "missing return")
  let q : GapPlan.Demand := ⟨pc,.word 1,.word 0,4⟩
  let gaps := GapPlan.analyze p #[q]
  unless gaps.proveGap pc q.high q.low q.width do throw (IO.userError "scalar difference at return")
