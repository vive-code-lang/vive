-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Rendered.Groups
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.EffectSummary

open Vive Vive.Core

-- An opaque joined arm and an ordinary constant caller share the same
-- private callee. Only the ordinary site may redirect to the fast body.
private def source := "proc select_value in n:word out?:word ok = out err =\n  eq n 1 -> one other\none: set out 11\n  return ok\nother: set out 17\n  return ok\nend\nproc joined in a:word b:word x?:word y?:word ok = x y err =\n  locals l:word r:word\n  parallel select_value a l | select_value b r -> both fail fail fail fail\nboth: set x l\n  set y r\n  return ok\nfail: return err\nend\nproc direct in out?:word ok = out err =\n  locals n:word\n  set n 1\n  call select_value n out ?\n  return ok\nend"

private def callTargets (caller : CheckedProc) : List String :=
  caller.code.toList.filterMap fun instr =>
    match instr with
    | .step (.call name ..) .. => some name
    | _ => none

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

-- Each fixed call resolves the same branch. Crossing modes with widths
-- can exceed the trial budget. Pairing each mode with one width fits
-- the budget, but the dynamic mode has no smaller residual.
private def refined (width : Nat) (byMode := false) : IO Unit := do
  let dynamic := if byMode then width else 8
  let fixed := if byMode then 8 else width
  let text := s!"pub proc convert in mode:word width:word bias:word x:word out?:word ok = out err =
  eq mode 1 -> shifted mixed
shifted: add out x width
  return ok
mixed: add out x bias
  xor out out width
  mul out out mode
  return ok
end
pub proc pair in mode:word x:word a?:word b?:word c?:word d?:word ok = a b c d err =
  locals p:word q:word r:word s:word
  call convert 1 8 0 x p ?
  call convert mode {dynamic} 0 x q ?
  call convert 1 {fixed} 0 x r ?
  call convert mode {width} 0 x s ?
  set a p
  set b q
  set c r
  set d s
  return ok
end"
  let checked ← IO.ofExcept (Compiler.fromSource text)
  let plan := ContextCalls.prepare checked "pair" (InputPlan.analyze checked)
  let caller ← IO.ofExcept (plan.graph.procedure "pair")
  let [a,b,c,d] := callTargets caller | throw (IO.userError "expected four calls")
  let args := if width == 8 then [(0,1),(1,8),(2,0)] else [(0,1),(2,0)]
  unless a == c && b == "convert" && d == b && (plan.choices[a]?).any (·.arguments == args) do
    throw (IO.userError "expected the fixed calls to share one specialization")

-- The relay's own instructions cost the same with a fixed selector.
-- Its callers agree on the selector but supply different payloads.
private def forwarded : IO Unit := do
  let text := "proc pair in a?:word b?:word ok = a b err =
  locals p:word q:word
  call relay 1 8 p ?
  call relay 1 16 q ?
  set a p
  set b q
  return ok
end
proc relay in tag:word x:word y?:word ok = y err =
  call pick tag x y ?
  return ok
end
proc pick in tag:word x:word y?:word ok = y err =
  eq tag 1 -> keep other
keep: set y x
  return ok
other: set y 0
  return ok
end"
  let checked ← IO.ofExcept (Compiler.fromSource text)
  let plan := ContextCalls.prepare checked "pair" (InputPlan.analyze checked)
  unless (plan.choices["pick"]?).any (·.arguments == [(0,1)]) do
    throw (IO.userError "relay lost the shared selector or fixed a varying payload")
  let lowering ← IO.ofExcept (Native.Lowering.prepare checked "pair" "" false)
  let _ ← IO.ofExcept (Vive.Compiler.Rendered.Groups.verify checked lowering "pair")
  pure ()

-- The known selector forwards a checked call. Keep the arithmetic route and
-- entirely dynamic call on the general dispatcher.
private def partialDispatch : IO Unit := do
  let checked ← IO.ofExcept (Compiler.fromSource "places: word
arithmetic wrapping
fn checked x -> out
  guard x != 0
  return x ^ 17

pub fn dispatch mode x -> out
  if mode == 0 then return (x * 13 + 1) ^ x
  if mode == 1 then return ((x - 1) * x) ^ 3
  invoke checked x out ?

pub fn select mode x -> out
  a := dispatch(2 3)?
  b := dispatch(2 x)?
  c := dispatch(mode x)?
  d := dispatch(0 x)?
  return (a + b) ^ c ^ d")
  let plan := ContextCalls.prepare checked "select" (InputPlan.analyze checked)
  let caller ← IO.ofExcept (plan.graph.procedure "select")
  let [a,b,c,d] := callTargets caller | throw (IO.userError "expected four dispatch sites")
  unless a == b && c == "dispatch" && d == c && (plan.choices[a]?).any (·.arguments == [(0,2)]) do
    throw (IO.userError "expected only forwarding calls to share a specialized frame")

def main : IO Unit := do
  forwarded
  partialDispatch
  refined 8
  refined 16
  refined 16 (byMode := true)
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
