-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Concurrency.Bridge
import Vive.Compiler.Optimization
import Vive.Core.KeyLower
import Vive.Core.Native.Prepare
import Vive.Compiler.Load

/-! Eliminating unreachable dependencies can switch the selected
    engine even though a fork or allocation remains. Check the
    target engine bridge after the actual native preparation. -/
open Vive.Core Reference Interleaving

private def Equivalent (p : Checked) (name : String) (allOptions : Bool) :=
  ∀ q, p.findProc? name = some q → ∀ args, FrameOccupancy.Composition.Inputs p.records q.decl args →
  ∀ cfg, allOptions = true ∨ cfg = {} → ∀ policy mem stop final_,
    (∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] mem = .ok (stop,final_)) ↔
    ∃ fuel, (Scheduler.execute p q args (Runnable.grants q) cfg policy fuel mem).map (fun out => (out.stop,out.memory)) = .ok (stop,final_)

private def verify (graph : Checked) (name : String) (allOptions : Bool) : Result (PLift (Equivalent graph name allOptions)) := do
  let c ← Bridge.certify graph name
  if h : c.arbitrary = allOptions then
    return ⟨fun _ found _ typed _ options _ _ _ _ => c.runWith (by rwa [h]) found typed⟩
  throw s!"{name}: unexpected configuration dependence"

run_cmd
  for (file,names) in [("bench/optimizer/reach-fork/forks.vive",["both_ok","both_failed","active_left","active_right"]),
      ("bench/optimizer/reach/fork.vive",["main"]),("examples/dispatch-miss.vive",["main"])] do
    let p ← Vive.Compiler.load ("../../core/" ++ file)
    for name in names do
      let (graph,_) ← IO.ofExcept (p.prepareRoots name)
      let target ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph name "" false (boundary := .host))
      let all := name != "active_right" && file != "examples/dispatch-miss.vive"
      discard <| IO.ofExcept (verify target.graph name all)

-- Removing either order changes the disposal trace without changing the worker code.
run_cmd
  let body := "proc trap in a:owner b:owner ok = err =
  unwind a b
  fault
end
proc caller in c:owner d:owner x:owner y:owner ok = err =
  unwind c d
  call trap x y ?
  return ok
end"
  let p ← IO.ofExcept (Vive.Compiler.fromSource body)
  for row in ["","unwind a b","unwind c d"] do
    let q ← IO.ofExcept (Vive.Compiler.fromSource (if row.isEmpty then body else body.replace row ""))
    let exact_ := Vive.Compiler.Optimization.align p q "caller"
    let projected := Vive.Compiler.Optimization.checkProjection ⟨p.declarations,.frame⟩ p q "caller"
    unless exact_.isOk == row.isEmpty && projected.isOk == row.isEmpty do
      throwError "unexpected optimization decision after removing '{row}'"
