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
  let graph ← IO.ofExcept (lowerKeys source "header_field")
  let compiled ← IO.ofExcept (Optimizer.run graph "header_field")
  let some header := compiled.procedures.find? (·.proc.decl.name == "header_field") | throw (IO.userError "header")
  let physical := header.proc.code.toList.zipIdx.filterMap fun (_,pc) =>
    header.bitDemand.windows[pc]?.map fun w => (w.offset,w.layout,w.shift)
  unless physical == [(1,.u16le,8),(5,.u16be,8)] do
    throw (IO.userError s!"endian field footprints {repr physical}")
  for (root,narrow) in [("header_through_calls",true),("header_full_exit",false)] do
    let graph ← IO.ofExcept (lowerKeys source root)
    let compiled ← IO.ofExcept (Optimizer.run graph root)
    let some reader := compiled.procedures.find? (fun w => BitDemand.hasWide w.proc) | throw (IO.userError root)
    let windows := reader.bitDemand.windows.toList.map (fun (_,w) => (w.offset,w.layout.bytes))
    unless windows == (if narrow then [(5,2)] else []) do
      throw (IO.userError s!"{root}: helper physical windows {repr windows}")
  let some p := source.findProc? "word_distance" | throw (IO.userError "word_distance")
  let some pc := p.code.findIdx? (fun i => i matches .ret true) | throw (IO.userError "missing return")
  let q : GapPlan.Demand := ⟨pc,.word 1,.word 0,4⟩
  let gaps := GapPlan.analyze p #[q]
  unless gaps.proveGap pc q.high q.low q.width do throw (IO.userError "scalar difference at return")
