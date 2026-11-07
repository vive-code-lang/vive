import Vive.Core.Instantiation.Callees

/-! Propagate unwinding and worker exclusions over ordinary calls. An unresolved
    library call considers every binding. A concrete caller follows only its own
    specialization, including calls forwarded through a generic helper. -/
namespace Vive.Core

/-- A faulting call transfers its actuals. All other live caller slots unwind. -/
def Instr.faultArgsWith (blocked : String → List Ty → Bool) : Instr → Option (List Nat)
  | .fault | .step (.hash ..) .. => some []
  | .step (.equal a b) .. | .step (.compareKeys _ a b) .. => if a == b then none else some []
  | .step (.call name types args _) .. => if blocked name types then some args else none
  | _ => none

def Instr.faultArgs (faulty : List String) : Instr → Option (List Nat) :=
  Instr.faultArgsWith fun name _ => faulty.contains name

structure CallRestrictions where
  names : List String
  instances : List (ProcInstance × Bool) := []

def CallRestrictions.contains (r : CallRestrictions) (name : String) (types : List Ty) : Bool :=
  (r.instances.lookup ⟨name, types⟩).getD (r.names.contains name)

private def propagate [BEq α] (vertices : Nat) (edges : List (α × α)) (seeds : List α) : List α := Id.run do
  let mut reached := seeds
  for _ in [:vertices] do
    let before := reached.length
    for (caller, callee) in edges do
      if reached.contains callee && !reached.contains caller then reached := caller :: reached
    if before == reached.length then break
  return reached

private inductive Site where
  | direct
  | call (name : String)

def Checked.callRestrictions (p : Checked) (instances : List ProcInstance) (workers : Bool) :
    Result CallRestrictions := do
  let mut direct := []
  let mut openMethods := []
  let mut edges := []
  for proc in p.procs do
    let d := proc.decl
    if let some (.linked worker) := d.nativeLeaf then
      if !workers && worker.mayFault then direct := d.name :: direct
      if workers && !worker.workerSafe then direct := d.name :: direct
    else if workers && d.nativeLeaf.isSome && !d.threadSafeForeign then direct := d.name :: direct
    if let some bindings := p.methods.lookup d.name then
      if !bindings.hasDefault && bindings.targets.isEmpty && bindings.receivers.isEmpty then openMethods := d.name :: openMethods
      for target in bindings.targets.map Prod.snd ++ bindings.receivers.map Prod.snd do
        edges := (d.name, target) :: edges
    let sites ← proc.filterMapReachable fun ins _ => match ins with
      | .step (.call name ..) .. => if workers then none else some (Site.call name)
      | _ => if (ins.faultArgs []).isSome then some .direct else none
    for site in sites do
      match site with
      | .direct => direct := d.name :: direct
      | .call name => edges := (d.name, name) :: edges
    if workers then
      for ins in proc.code do
        if let .step (.call name ..) .. := ins then edges := (d.name, name) :: edges
  let names := propagate p.procs.length edges (openMethods ++ direct)
  if instances.isEmpty then return ⟨names, []⟩
  let mut concreteEdges := []
  for inst in instances do
    let d ← p.procedure inst.name
    let calls ← p.selectCallees (← d.calleesAt inst.types)
    for callee in calls do concreteEdges := (inst, callee) :: concreteEdges
  let blocked := propagate instances.length concreteEdges (instances.filter fun i => direct.contains i.name)
  return ⟨names, instances.map fun i => (i, blocked.contains i)⟩

def Checked.faultingProcs (p : Checked) : Result (List String) := do
  return (← p.callRestrictions [] false).names

end Vive.Core
