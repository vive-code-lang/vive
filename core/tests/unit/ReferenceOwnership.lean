-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Inspect
import Vive.Core.Reference.FrameOccupancy.Execution

open Vive.Core Reference

private def source := "record Pair first:owner second:owner
private proc package in a:owner b:owner pair?:Pair ok pair err =
  pack pair a b
  return ok
end
proc compose in a:owner b:owner ok - err =
  locals p:Pair
  call package a b p ?
  drop p
  return ok
end"

/-- Even when a callee receives two well-shaped owners, a repeated
    actual would give it two copies of the same identity. -/
private def repeated : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource source | return false
  let some q := graph.findProc? "compose" | return false
  let input := Vive.Compiler.Inspect.declarations graph
  unless (FrameOccupancy.Composition.certify input graph "compose").isOk do return false
  let args : Slots := #[some (.owner 0 #[3]),some (.owner 1 #[4,5])]
  let m : Memory := {held := 3,owners := 2}
  let .ok (.returned true _,done) := Machine.exec graph {} 20 (Machine.frame q args) [] m | return false
  unless done.released == #[1,0] && done.held == 0 do return false
  let some (.step (.call name ts [a,_,p] []) y n) := (q.code[0]? : Option Instr) | return false
  let code := q.code.set! 0 (.step (.call name ts [a,a,p] []) y n)
  let edited := {q with graph := SSA.build q.decl code (SSA.signatures (graph.procs.map (·.decl)))}
  let procs := graph.procs.map fun f => if f.decl.name == "compose" then edited else f
  let altered := {graph with procs}
  let .ok (.returned true _,wrong) := Machine.exec altered {} 20 (Machine.frame edited args) [] m | return false
  return wrong.released == #[0,0] && !(FrameOccupancy.Composition.certify input altered "compose").isOk

#guard repeated
