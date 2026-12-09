-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Pipeline
import Vive.Core.Check.Capabilities
import Vive.HostView.ABI

/-! A public call needs the protocol grants of its reachable workers.
The default native preparation uses the call graph after specialization
and constant propagation. Reference uses the checked host graph for admission
when the original closure mentions a protocol, and executes the
original workers. -/
namespace Vive.Core.Capabilities

def callableGraph (graph : Checked) (name : String) (admittedFields := true) : Result Checked := do
  let calls ← Optimizer.throughCalls graph name true {} {admittedFields, isCallback := (HostView.ABI.direct none).isCallback}
  return calls.called.graph

def checkCallableRoot (graph : Checked) (name : String) (admittedFields := true) : Result Unit :=
  match checkCallable graph with
  | .ok () => .ok ()
  | .error reason =>
    match callableGraph graph name admittedFields with
    | .ok retained => checkCallable retained
    | .error _ => .error reason

@[simp] theorem checkCallableRoot_valid (valid : checkCallable graph = .ok ()) :
    checkCallableRoot graph name = .ok () := by simp [checkCallableRoot,valid]

theorem checkCallableRoot_fallback (raw : checkCallable graph = .error why)
    (actual : callableGraph graph name admittedFields = .ok selected) : checkCallableRoot graph name admittedFields = checkCallable selected := by
  simp [checkCallableRoot,raw,actual]

end Vive.Core.Capabilities
