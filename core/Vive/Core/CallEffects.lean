-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.CallEffects.Restrictions
import Vive.Core.Instantiation.Callees

/-! Propagate unwinding and worker exclusions over ordinary calls. An unresolved
    library call considers every binding. A concrete caller follows only its own
    specialization, including calls forwarded through a generic helper.
    CallEffects.Closure proves that admission is preserved across call edges. -/
namespace Vive.Core

def CallPolicy.instanceEdges (p : Checked) (instances : List ProcInstance) : Result (List (ProcInstance × ProcInstance)) :=
  let index := p.proceduresByName
  let methods := p.methodReader instances.length
  instances.foldlM (fun edges inst => do
    let calls ← p.indexedCallees index inst methods.select
    return calls.foldl (fun acc callee => (inst,callee) :: acc) edges) []

def CallPolicy.decisions (p : Checked) (instances : List ProcInstance) (direct : List String) :
    Result (List (ProcInstance × Bool)) := do
  if instances.isEmpty then return []
  let edges ← instanceEdges p instances
  let seed := Std.HashSet.ofList direct
  let blocked := Std.HashSet.ofList (← dependents edges (instances.filter fun i => seed.contains i.name))
  return instances.map fun i => (i, blocked.contains i)

def CallPolicy.openEffects (p : Checked) (direct : List String) (edges : List (String × String))
    (blocked : Std.HashSet String) : Result (Option OpenCallEffects) := do
  if p.methods.isEmpty then return none
  let choices := Methods.choices p.methods
  if choices.isEmpty then return none
  -- A restriction reached without crossing a method holds for every specialization.
  -- A path crossing an open choice must be checked with the concrete types.
  let dynamic := Std.HashSet.ofList choices
  let fixedEdges := edges.filter fun (caller, _) => !dynamic.contains caller
  let intrinsic ← dependents fixedEdges (direct.filter (!dynamic.contains ·))
  -- Only the defining module can specialize an ordinary generic. The
  -- restriction graph already visits its default and every override.
  -- Extensible methods remain conditional, even through a closed helper.
  let closed := Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if q.decl.isMethod || q.decl.policyDefault then none else some q.decl.name
  let seeds := choices.filter fun n => !closed.contains n || blocked.contains n
  let dependent := Std.HashSet.ofList (← dependents edges seeds)
  let methods := p.methods.filter fun (n,_) => dependent.contains n
  return some ⟨.ofList methods,.ofList intrinsic,dependent⟩

/-- Propagate local exclusions across selected instances and open methods. -/
def CallPolicy.propagate (p : Checked) (instances : List ProcInstance) (s : Sources) : Result CallRestrictions := do
  let names ← s.names
  let decisions ← CallPolicy.decisions p instances s.direct
  let blocked := Std.HashSet.ofList names
  let openEffects ← CallPolicy.openEffects p s.direct s.edges blocked
  return {names, blocked, nativeTypes := s.native, instances := decisions, openEffects}

def Checked.callRestrictions (p : Checked) (instances : List ProcInstance) (policy : CallPolicy) :
    Result CallRestrictions := do
  CallPolicy.propagate p instances (← policy.sources p)

end Vive.Core
