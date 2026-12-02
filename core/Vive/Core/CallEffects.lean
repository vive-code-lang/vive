import Vive.Core.Instantiation.Callees
import Vive.Core.TypeBindings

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

/-- Which open calls can change their effect when their types select another body. -/
structure OpenCallEffects where
  methods : Std.HashMap String ProcedureBindings
  intrinsic : Std.HashSet String
  dependent : Std.HashSet String

structure CallRestrictions where
  names : List String
  instances : List (ProcInstance × Bool) := []
  /-- Distinguish intrinsic restrictions from those depending on a selected method. -/
  openEffects : Option OpenCallEffects := none

def CallRestrictions.contains (r : CallRestrictions) (name : String) (types : List Ty) : Bool :=
  (r.instances.lookup ⟨name, types⟩).getD (r.names.contains name)

/-- One reverse-edge walk, including recursive components. Each vertex
    is expanded once regardless of the number of roots that share it. -/
def dependentNames [BEq α] [Hashable α] (edges : List (α × α)) (seeds : List α) : List α := Id.run do
  if seeds.isEmpty then return []
  let mut back : Std.HashMap α (List α) := {}
  for (caller, callee) in edges do
    back := back.alter callee fun xs => some (caller :: xs.getD [])
  let mut visited := Std.HashSet.ofList seeds
  let mut pending := visited.toList
  for _ in [:visited.size + edges.length] do
    let n :: rest := pending | break
    pending := rest
    for caller in back.getD n [] do
      let (seen,xs) := visited.containsThenInsert caller
      visited := xs
      unless seen do pending := caller :: pending
  return visited.toList

/-- Native operations may also be implicit in the representation. -/
def externalStorage (records : Std.HashMap String Record) (types : List Ty) : Result Bool := do
  return (← Ty.storedTypes records types).any fun
    | .host .. => true
    | .named n _ => (records[n]?).any fun r =>
        r.isHostOwned || r.isHostView || r.allocator.isSome || !r.vtable.isEmpty
    | _ => false

private inductive Site where
  | direct
  | call (name : String)

private structure RestrictionGraph where
  direct : List String
  openMethods : List String
  edges : List (String × String)

private def Checked.restrictionGraph (p : Checked) (workers isolated : Bool) : Result RestrictionGraph := do
  let mut direct := []
  let mut openMethods := []
  let mut edges := []
  let records := Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  for proc in p.procs do
    let d := proc.decl
    if let some (.linked worker) := d.nativeLeaf then
      if !workers && worker.mayFault then direct := d.name :: direct
      if workers && !worker.workerSafe then direct := d.name :: direct
    else if workers && d.nativeLeaf.isSome && !d.threadSafeForeign then direct := d.name :: direct
    if isolated then
      let external := match d.nativeLeaf with
        | some (.linked w) => !w.isolated
        | some _ => true
        | none => false
      if external || d.capabilities.used || proc.code.any (· matches .step (.protocol _) .. | .step .choice ..) ||
          (← externalStorage records (d.slots.map (·.ty))) then
        direct := d.name :: direct
    if let some (name,_) := d.callback then edges := (d.name,name) :: edges
    if let some bindings := p.methods.lookup d.name then
      if !bindings.hasDefault && bindings.targets.isEmpty && bindings.receivers.isEmpty && bindings.families.isEmpty then openMethods := d.name :: openMethods
      for target in bindings.targets.map Prod.snd ++ bindings.receivers.map Prod.snd ++ bindings.families.map (·.2.target) do
        edges := (d.name, target) :: edges
    let sites ← proc.filterMapReachable fun ins _ => match ins with
      | .step (.call name ..) .. => if workers then none else some (Site.call name)
      | .fault => if proc.excludesExplicitFault then none else some .direct
      | _ => if (ins.faultArgs []).isSome then some .direct else none
    for site in sites do
      match site with
      | .direct => direct := d.name :: direct
      | .call name => edges := (d.name, name) :: edges
    if workers then
      for ins in proc.code do
        if let .step (.call name ..) .. := ins then edges := (d.name, name) :: edges
  return ⟨direct, openMethods, edges⟩

private def RestrictionGraph.resolve (g : RestrictionGraph) (p : Checked)
    (instances : List ProcInstance) : Result CallRestrictions := do
  let names := dependentNames g.edges (g.openMethods ++ g.direct)
  if instances.isEmpty then return {names}
  let mut concreteEdges := []
  for inst in instances do
    let d ← p.procedure inst.name
    let calls ← p.selectCallees (← d.calleesAt inst.types)
    for callee in calls do concreteEdges := (inst, callee) :: concreteEdges
  let direct := Std.HashSet.ofList g.direct
  let blocked := Std.HashSet.ofList (dependentNames concreteEdges (instances.filter fun i => direct.contains i.name))
  return {names, instances := instances.map fun i => (i, blocked.contains i)}

/-- A frame needs implicit disposal if its callee can fault. An open callee may
    acquire or lose that effect when its type arguments select an implementation. -/
inductive FaultEffect where
  | safe | canFault | conditional
  deriving BEq, Inhabited

private def CallRestrictions.bodyEffect (r : CallRestrictions) (f : OpenCallEffects) (name : String) (types : List Ty) : FaultEffect :=
  match r.instances.lookup ⟨name, types⟩ with
  | some result => if result then .canFault else .safe
  | none =>
    if f.intrinsic.contains name then .canFault
    else if f.dependent.contains name then .conditional
    else if r.names.contains name then .canFault else .safe

def CallRestrictions.callEffect (r : CallRestrictions) (name : String) (types : List Ty) : FaultEffect := Id.run do
  let some f := r.openEffects | return if r.contains name types then .canFault else .safe
  if let some b := f.methods[name]? then
    if let some target := b.targets.lookup types then return r.bodyEffect f target []
    if let some target := b.fixedReceiver? types then return r.bodyEffect f target types.tail
    if let some (target,args) := b.familyTarget? types then return r.bodyEffect f target args
    if !b.hasDefault || b.mayOverride types then return .conditional
  return r.bodyEffect f name types

def Checked.callRestrictions (p : Checked) (instances : List ProcInstance) (workers : Bool) (isolated := false) :
    Result CallRestrictions := do
  let graph ← p.restrictionGraph workers isolated
  let known ← graph.resolve p instances
  if p.methods.isEmpty then return known
  let choices := p.methods.filterMap fun (name, b) =>
    if !b.hasDefault || !b.targets.isEmpty || !b.receivers.isEmpty || !b.families.isEmpty then some name else none
  if choices.isEmpty then return known
  -- A restriction reached without crossing a method holds for every specialization.
  -- A path crossing an open choice must be checked with the concrete types.
  let dynamic := Std.HashSet.ofList choices
  let fixedEdges := graph.edges.filter fun (caller, _) => !dynamic.contains caller
  let intrinsic := dependentNames fixedEdges (graph.direct.filter (!dynamic.contains ·))
  -- Only the defining module can specialize an ordinary generic. The
  -- restriction graph already visits its default and every override.
  -- Extensible methods remain conditional, even through a closed helper.
  let closed := Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if q.decl.isMethod || q.decl.policyDefault then none else some q.decl.name
  let blocked := Std.HashSet.ofList known.names
  let seeds := choices.filter fun n => !closed.contains n || blocked.contains n
  let dependent := Std.HashSet.ofList (dependentNames graph.edges seeds)
  let methods := p.methods.filter fun (n,_) => dependent.contains n
  return {known with openEffects := some ⟨.ofList methods, .ofList intrinsic, dependent⟩}

def Checked.faultingProcs (p : Checked) : Result (List String) := do
  return (← p.callRestrictions [] false).names

end Vive.Core
