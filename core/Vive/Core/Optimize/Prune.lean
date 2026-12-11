-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

namespace Vive.Core.Optimizer

/-- Replace unreachable instructions with refusal at their original PCs. -/
def refuseDead? (source : Array Instr) (flow : ProcFlow) : Option (Array Instr) := Id.run do
  if flow.allReachable then return none
  let mut code := source
  let mut changed := false
  for h : pc in [:source.size] do
    if !flow.live[pc]! && !(source[pc] matches .ret false) then
      changed := true
      code := code.set! pc (.ret false)
  return if changed then some code else none

/-- SSA allocation preserves ordinary successors. Prune edited edges
    before rebuilding the worker so it needs just one allocation. -/
def pruneCode (code : Array Instr) : Result (Array Instr) := do
  return (refuseDead? code (← ProcFlow.ofCode code)).getD code

def prune (p : CheckedProc) : Result CheckedProc := do
  if p.code.isEmpty then return p
  let flow ← p.graph.flow.get
  return (refuseDead? p.code flow).elim p fun code => p.withCode code

end Vive.Core.Optimizer
