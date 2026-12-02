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
  blocked : Std.HashSet String := .ofList names
  selected : Std.HashMap ProcInstance Bool := .ofList instances
  nativeTypes : Std.HashSet String := {}
  /-- Distinguish intrinsic restrictions from those depending on a selected method. -/
  openEffects : Option OpenCallEffects := none

def CallRestrictions.contains (r : CallRestrictions) (name : String) (types : List Ty) : Bool :=
  r.selected.getD ⟨name, types⟩ (r.blocked.contains name)

/-- A restriction flows from a callee to its callers, including inside an
    SCC. Only the affected callers enter the certified reachability walk. -/
private def predecessors {α : Type} [BEq α] [Hashable α] (edges : List (α × α)) :
    Std.HashMap α (List α) :=
  edges.foldr (fun (caller,callee) index =>
    index.insert callee (caller :: index[callee]?.getD [])) {}

private theorem predecessor {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    {a b : α} {edges : List (α × α)} (present : (a,b) ∈ edges) :
    a ∈ (predecessors edges)[b]?.getD [] := by
  induction edges with
  | nil => cases present
  | cons item rest ih =>
    obtain ⟨c,k⟩ := item
    rcases List.mem_cons.mp present with same | later
    · cases same
      simp [predecessors]
    · by_cases same : k = b
      · subst k
        simpa [predecessors] using List.mem_cons_of_mem c (ih later)
      · simpa [predecessors,Std.HashMap.getElem?_insert,same] using ih later

def dependents {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α) : Result (List α) :=
  if seeds.isEmpty then .ok [] else
    let back := predecessors edges
    Analysis.Reachable.reachableFromRoots seeds fun n => .ok (back[n]?.getD [])

/-- An admitted vertex has no direct exclusion, and each callee stays
    admitted. This also holds when nodes identify concrete method instances. -/
theorem unaffected_calls {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {a : α} {edges : List (α × α)} {seeds excluded : List α}
    (solved : dependents edges seeds = .ok excluded) (admitted : a ∉ excluded) :
    a ∉ seeds ∧ ∀ b, (a,b) ∈ edges → b ∉ excluded := by
  cases seeds with
  | nil =>
    simp [dependents] at solved
    simp [solved]
  | cons h t =>
    simp only [dependents,List.isEmpty_cons,Bool.false_eq_true,if_false] at solved
    obtain ⟨_,exactly,closed⟩ := Analysis.Reachable.reachableFromRoots_exact solved
    refine ⟨fun seed => admitted ((exactly a).mpr (.root seed)),?_⟩
    intro b edge unsafe_
    obtain ⟨cs,hcs,all⟩ := closed b unsafe_
    cases Except.ok.inj hcs
    exact admitted (all a (predecessor edge))

/-- Inspect the type spelling once. Nominal representation dependencies are
    computed once per graph, even for recursive generic stores. Explicit type
    arguments also matter when a callee installs one in hidden local storage. -/
private partial def nativeType (test : String → Bool) : Ty → Bool
  | .host .. => true
  | .named n ts => test n || ts.any (nativeType test)
  | .view _ t | .array _ t | .cell t | .buf t | .slots t | .compact t | .ref t | .slice t =>
    nativeType test t
  | _ => false

private partial def nominalEdges (caller : String) (edges : List (String × String)) : Ty → List (String × String)
  | .named n ts => ts.foldl (nominalEdges caller) ((caller,n) :: edges)
  | .view _ t | .array _ t | .cell t | .buf t | .slots t | .compact t | .ref t | .slice t =>
    nominalEdges caller edges t
  | _ => edges

/-- A storage provider supplies no concurrency guarantee for implicit
    allocation or disposal. Opaque host views also escape isolation. -/
private def nativeTypes (records : List Record) : Result (Std.HashSet String) := do
  let seeds := records.filterMap fun r =>
    if r.isHostOwned || r.isHostView || r.allocator.isSome || !r.vtable.isEmpty ||
        r.fields.any (fun f => nativeType (fun _ => false) f.ty) then some r.name else none
  if seeds.isEmpty then return {}
  let mut edges := []
  for r in records do
    for f in r.fields do edges := nominalEdges r.name edges f.ty
  return .ofList (← dependents edges seeds)

def CallRestrictions.external (effects : CallRestrictions) (types : List Ty) :=
  types.any (nativeType effects.nativeTypes.contains)

/-- Stronger policies include every exclusion of the weaker ones. -/
inductive CallPolicy where
  | noFault | concurrent | isolated
  deriving BEq, Inhabited

private def CheckedProc.violation? (q : CheckedProc) (policy : CallPolicy)
    (native : Std.HashSet String) : Result (Option String) := do
  let d := q.decl
  if let some (.linked w) := d.nativeLeaf then
    if w.mayFault then return some "imported worker can fault"
    if policy != .noFault && !w.workerSafe then return some "imported worker lacks concurrent-call permission"
    if policy == .isolated && !w.isolated then return some "imported worker is not isolated"
  else if d.nativeLeaf.isSome then
    if policy == .isolated then return some "native provider"
    if policy == .concurrent && !d.threadSafeForeign then return some "provider lacks threadsafe permission"
  if policy == .isolated && d.capabilities.used then return some "protocol authority"
  if policy != .noFault && d.slots.any (fun s => nativeType native.contains s.ty) then
    return some "storage with an implicit native provider"
  let sites ← q.filterMapReachable fun ins _ => match ins with
    | .step (.call _ ts ..) .. =>
      if policy != .noFault && ts.any (nativeType native.contains) then some "native type argument" else none
    | .step (.protocol _) .. | .step .choice .. =>
      if policy == .isolated then some "protocol or external choice" else none
    | .fault => if q.excludesExplicitFault then none else some "reachable fault"
    | _ => if (ins.faultArgs []).isSome then some "faulting operation" else none
  return sites.head?

private structure RestrictionGraph where
  nativeTypes : Std.HashSet String
  direct : List String
  openMethods : List String
  edges : List (String × String)

private def Checked.restrictionGraph (p : Checked) (policy : CallPolicy) : Result RestrictionGraph := do
  let mut direct := []
  let mut openMethods := []
  let mut edges := []
  let externalTypes ← if policy == .noFault then pure {} else nativeTypes p.records
  let methods := Std.HashMap.ofList p.methods
  for proc in p.procs do
    let name := proc.decl.name
    if (← proc.violation? policy externalTypes).isSome then direct := name :: direct
    if let some bindings := methods[name]? then
      if !bindings.hasDefault && bindings.targets.isEmpty && bindings.receivers.isEmpty && bindings.families.isEmpty then
        openMethods := name :: openMethods
      for target in bindings.targets.map Prod.snd ++ bindings.receivers.map Prod.snd ++ bindings.families.map (·.2.target) do
        edges := (name, target) :: edges
    for (callee,_) in ← proc.callSites do edges := (name, callee) :: edges
  return ⟨externalTypes, direct, openMethods, edges⟩

private def RestrictionGraph.resolve (g : RestrictionGraph) (p : Checked)
    (instances : List ProcInstance) : Result CallRestrictions := do
  let names ← dependents g.edges (g.openMethods ++ g.direct)
  if instances.isEmpty then return {names, nativeTypes := g.nativeTypes}
  let procs := p.proceduresByName
  let mut concreteEdges := []
  for inst in instances do
    let some d := procs[inst.name]? | throw s!"unknown procedure '{inst.name}'"
    let calls ← p.selectCallees (← d.calleesAt inst.types)
    for callee in calls do concreteEdges := (inst, callee) :: concreteEdges
  let direct := Std.HashSet.ofList g.direct
  let blocked := Std.HashSet.ofList (← dependents concreteEdges (instances.filter fun i => direct.contains i.name))
  return {names, nativeTypes := g.nativeTypes, instances := instances.map fun i => (i, blocked.contains i)}

/-- Conditional permission is an obligation on the selected implementation. -/
inductive EffectVerdict where
  | safe | excluded | conditional
  deriving BEq, Inhabited

private def CallRestrictions.bodyEffect (r : CallRestrictions) (f : OpenCallEffects) (name : String) (types : List Ty) : EffectVerdict :=
  match r.selected[ProcInstance.mk name types]? with
  | some result => if result then .excluded else .safe
  | none =>
    if f.intrinsic.contains name then .excluded
    else if f.dependent.contains name then .conditional
    else if r.blocked.contains name then .excluded else .safe

def CallRestrictions.callEffect (r : CallRestrictions) (name : String) (types : List Ty) : EffectVerdict := Id.run do
  let some f := r.openEffects | return if r.contains name types then .excluded else .safe
  if let some b := f.methods[name]? then
    if let some target := b.targets.lookup types then return r.bodyEffect f target []
    if let some target := b.fixedReceiver? types then return r.bodyEffect f target types.tail
    if let some (target,args) := b.familyTarget? types then return r.bodyEffect f target args
    if !b.hasDefault || b.mayOverride types then return .conditional
  return r.bodyEffect f name types

def Checked.callRestrictions (p : Checked) (instances : List ProcInstance) (policy : CallPolicy) :
    Result CallRestrictions := do
  let graph ← p.restrictionGraph policy
  let known ← graph.resolve p instances
  if p.methods.isEmpty then return known
  let choices := p.methods.filterMap fun (name, b) =>
    if !b.hasDefault || !b.targets.isEmpty || !b.receivers.isEmpty || !b.families.isEmpty then some name else none
  if choices.isEmpty then return known
  -- A restriction reached without crossing a method holds for every specialization.
  -- A path crossing an open choice must be checked with the concrete types.
  let dynamic := Std.HashSet.ofList choices
  let fixedEdges := graph.edges.filter fun (caller, _) => !dynamic.contains caller
  let intrinsic ← dependents fixedEdges (graph.direct.filter (!dynamic.contains ·))
  -- Only the defining module can specialize an ordinary generic. The
  -- restriction graph already visits its default and every override.
  -- Extensible methods remain conditional, even through a closed helper.
  let closed := Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if q.decl.isMethod || q.decl.policyDefault then none else some q.decl.name
  let blocked := known.blocked
  let seeds := choices.filter fun n => !closed.contains n || blocked.contains n
  let dependent := Std.HashSet.ofList (← dependents graph.edges seeds)
  let methods := p.methods.filter fun (n,_) => dependent.contains n
  return {known with openEffects := some ⟨.ofList methods, .ofList intrinsic, dependent⟩}

/-- On refusal, follow only the selected edges to the first excluded body.
    Successful queries never construct a path or store diagnostic strings. -/
def CallRestrictions.explain (r : CallRestrictions) (p : Checked) (policy : CallPolicy)
    (first : ProcInstance) : Result String := do
  let mut seen : Std.HashSet ProcInstance := {}
  let mut pending := [(first, ([] : List String))]
  let procs := p.proceduresByName
  while !pending.isEmpty do
    let (inst,parents) := pending.head!
    pending := pending.tail!
    let selected := (p.methods.select inst).toOption.getD inst
    if seen.contains selected then continue
    seen := seen.insert selected
    let some q := procs[selected.name]? | continue
    let path := q.decl.sourceName :: parents
    if let some why ← q.violation? policy r.nativeTypes then
      return s!" ({String.intercalate " → " path.reverse}, {why} at {q.decl.location})"
    for next in (← q.calleesAt selected.types).reverse do
      if r.callEffect next.name next.types == .excluded then pending := (next,path) :: pending
  return ""

def Checked.faultingProcs (p : Checked) : Result (List String) := do
  return (← p.callRestrictions [] .noFault).names

end Vive.Core
