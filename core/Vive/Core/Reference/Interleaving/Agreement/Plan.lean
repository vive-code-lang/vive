-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement.Rules
import Vive.Core.Reference.Interleaving.Waiting.Network.Completion
import Vive.Core.Reference.Interleaving.Authority.Check

/-! # The finite network and its pairwise commutation certificate -/
namespace Vive.Core.Reference.Interleaving.Agreement

namespace Strong
open Waiting.Network (Covered)

structure Plan (src : Program) (graph : Checked) (name : String) where
  scope : Hosted.Certificate src graph name
  ready : Runnable.Certificate src graph scope.proc scope.frame.names
  closed : graph.procs.all (·.decl.nativeLeaf.isNone)
  network : Covered graph scope.proc

def plan (src : Program) (p : Checked) (name : String) : Result (Plan src p name) := do
  if closed : p.procs.all (·.decl.nativeLeaf.isNone) then
    let scope ← (Hosted.certify src p name).mapError reprStr
    let network ← Waiting.Network.certify p scope.proc
    let grants ← (Authority.certify p).mapError reprStr
    let ready ← (Runnable.certify src p name scope.proc scope.frame.names scope.resolved grants).mapError reprStr
    return ⟨scope,ready,closed,network⟩
  throw "the graph has native providers"

structure Certificate (src : Program) (graph : Checked) (name : String) extends Plan src graph name where
  squares : network.states.all (compatible graph)

def certify (src : Program) (p : Checked) (name : String) : Result (Certificate src p name) := do
  let c ← plan src p name
  if squares : c.network.states.all (compatible p) then return ⟨c,squares⟩
  throw "the network admits a pair of worker actions without a commutation proof"

end Strong

end Vive.Core.Reference.Interleaving.Agreement
