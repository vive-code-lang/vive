-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.EffectSummary

open Vive Vive.Core

-- An opaque joined arm and an ordinary constant caller share the same
-- private callee. Only the ordinary site may redirect to the fast body.
private def source := "private proc select_value in n:word out?:word ok = out err =\n  eq n 1 -> one other\none: set out 11\n  return ok\nother: set out 17\n  return ok\nend\nproc joined in a:word b:word x?:word y?:word ok = x y err =\n  locals l:word r:word\n  parallel select_value a l | select_value b r -> both fail fail fail fail\nboth: set x l\n  set y r\n  return ok\nfail: return err\nend\nproc direct in out?:word ok = out err =\n  locals n:word\n  set n 1\n  call select_value n out ?\n  return ok\nend"

private def exactAccesses : IO Unit := do
  let body := "proc read in data:bytes index:word flag:word out?:word ok = out err =\n  locals tmp:word\n  eq flag 0 -> left right\nleft: bytes.read tmp data index u32le else failed\n  jump done\nright: bytes.read tmp data index u32le else failed\ndone: set out tmp\n  return ok\nfailed: return err\nend"
  let summary := fun (text : String) => do
    let graph ← IO.ofExcept (Compiler.fromSource text)
    let effects := EffectPlan.build graph (InputPlan.analyze graph)
    return (effects.summary "read").exactAccess
  let expected : ExactAccess := ⟨0,.reg 1,some .u32le,.read 3⟩
  unless (← summary body) == some expected do throw (IO.userError "joined reads lost their result")
  for changed in [body.replace "done: set out tmp" "done: set out 9",
                  body.replace "failed: return err" "failed: set index 0\n  return err",
                  body.replace "right: bytes.read tmp data index u32le" "right: bytes.read tmp data index u32be",
                  body.replace "failed: return err" "failed: jump failed"] do
    unless (← summary changed).isNone do throw (IO.userError "exact read lost an observable result or exit")

-- All calls pass the same bias. Only the first also fixes the mode.
private def refined : IO Unit := do
  let text := "proc adjust in mode:word bias:word out?:word ok = out err =
  eq mode 1 -> add_bias subtract_bias
add_bias: add out bias mode
  return ok
subtract_bias: sub out bias mode
  return ok
end
proc pair in mode:word left?:word right?:word ok = left right err =
  locals a:word b:word
  call adjust 1 0 a ?
  call adjust mode 0 b ?
  set left a
  set right b
  return ok
end"
  let checked ← IO.ofExcept (Compiler.fromSource text)
  let plan := ContextCalls.prepare checked "pair" (InputPlan.analyze checked)
  let caller ← IO.ofExcept (plan.graph.procedure "pair")
  let calls := caller.code.toList.filterMap fun instr =>
    match instr with
    | .step (.call name ..) .. => some name
    | _ => none
  let [first,second] := calls | throw (IO.userError "expected both calls")
  unless second == "adjust" && (plan.choices[first]?).any (·.source == "adjust") do
    throw (IO.userError "expected only the fixed call to specialize")

def main : IO Unit := do
  refined
  exactAccesses
  let checked ← IO.ofExcept (Compiler.fromSource source)
  let plan := ContextCalls.prepare checked "direct" (InputPlan.analyze checked)
  unless plan.choices.toList.any (fun (n,c) => n != "select_value" && c.source == "select_value") do
    throw (IO.userError "ordinary call lost its constant specialization")
  let joined ← IO.ofExcept (plan.graph.procedure "joined")
  for pc in Parallel.gates joined do
    let site ← IO.ofExcept (Parallel.site joined pc)
    unless site.left.name == "select_value" && site.right.name == "select_value" do
      throw (IO.userError "joined arms require the general worker")
