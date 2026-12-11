-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

namespace Vive.Core.Optimizer

/-- Replace unreachable instructions with refusal while preserving source PCs. -/
def prune (p : CheckedProc) : Result CheckedProc := do
  if p.code.isEmpty then return p
  let flow ← p.graph.flow.get
  if flow.allReachable then return p
  let mut code := p.code
  let mut changed := false
  for h : pc in [:p.code.size] do
    if !flow.live[pc]! && !(p.code[pc] matches .ret false) then
      changed := true
      code := code.set! pc (.ret false)
  return if changed then p.withCode code else p

end Vive.Core.Optimizer
