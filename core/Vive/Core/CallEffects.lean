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

private theorem predecessor_edge {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    {a b : α} {edges : List (α × α)} (hit : a ∈ (predecessors edges)[b]?.getD []) : (a,b) ∈ edges := by
  induction edges with
  | nil => simp [predecessors] at hit
  | cons pair rest ih =>
    obtain ⟨c,k⟩ := pair
    by_cases eq : k = b
    · subst k
      simp [predecessors] at hit
      exact hit.elim (fun same => by simp [same]) (fun later => .tail _ (ih later))
    apply List.mem_cons_of_mem
    exact ih (by simpa [predecessors,Std.HashMap.getElem?_insert,eq] using hit)

/-- All returned names follow from an original exclusion by walking
    backwards along declared edges. -/
theorem dependents_generated {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {edges : List (α × α)} {seeds found : List α} (run : dependents edges seeds = .ok found)
    (P : α → Prop) (roots : ∀ n ∈ seeds, P n)
    (closed : ∀ a b, (a,b) ∈ edges → P b → P a) : ∀ a ∈ found, P a := by
  intro a ha
  cases seeds with
  | nil => simp [dependents] at run; simp [run] at ha
  | cons s ss =>
    simp only [dependents,List.isEmpty_cons,Bool.false_eq_true,if_false] at run
    have path := ((Analysis.Reachable.reachableFromRoots_exact run).2.1 a).mp ha
    clear ha
    induction path with
    | root h => exact roots _ h
    | step _ edge mem ih => cases Except.ok.inj edge; exact closed _ _ (predecessor_edge mem) ih

/-- The executable reverse walk succeeds and stays within every finite
    set containing the seeds and closed under the given dependencies. -/
theorem dependents_least {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {edges : List (α × α)} {seeds allowed : List α} (roots : seeds ⊆ allowed)
    (closed : ∀ a b, (a,b) ∈ edges → b ∈ allowed → a ∈ allowed) :
    ∃ found, dependents edges seeds = .ok found ∧ found ⊆ allowed := by
  cases seeds with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons s ss =>
    let next := fun b : α => Except.ok (ε := String) ((predecessors edges)[b]?.getD [])
    obtain ⟨found,run⟩ := (Analysis.Reachable.admits_iff_finite_solution
      (roots := s :: ss) (callees := next)).mpr ⟨allowed,roots,
        fun b hit => ⟨_,rfl,fun a ha => closed a b (predecessor_edge ha) hit⟩⟩
    exact ⟨found,run,fun _ h => dependents_generated (edges := edges) (seeds := s :: ss)
      run (· ∈ allowed) (fun _ m => roots m) closed _ h⟩

/-- Inspect the type spelling once. Nominal representation dependencies are
    computed once per graph, even for recursive generic stores. Explicit type
    arguments also matter when a callee installs one in hidden local storage. -/
private partial def nativeType (test : String → Bool) : Ty → Bool
  | .host .. => true
  | .named n ts => test n || ts.any (nativeType test)
  | .view _ t | .array _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .compact t | .ref t | .slice t =>
    nativeType test t
  | _ => false

private partial def nominalEdges (caller : String) (edges : List (String × String)) : Ty → List (String × String)
  | .named n ts => ts.foldl (nominalEdges caller) ((caller,n) :: edges)
  | .view _ t | .array _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .compact t | .ref t | .slice t =>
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

structure PolicyViolation where
  reason : String
  pc : Option Nat := none

/-- An atomic membership operation communicates through its arena without waiting. -/
def Instr.nonblockingEffect? : Instr → Option (String × Nat)
  | .step (.destination (.claim _ view _)) .. => some ("slots.claim", view)
  | .step (.destination (.fill view ..)) .. => some ("slots.fill", view)
  | .step (.destination (.cancel view _)) .. => some ("slots.cancel", view)
  | _ => none

abbrev CallPolicy.nativeInput (native : Std.HashSet String) (t : Ty) := nativeType native.contains t

def CallPolicy.declarationIssue? (policy : CallPolicy) (native : Std.HashSet String)
    (d : Proc) : Option PolicyViolation := Id.run do
  if let some (.linked w) := d.nativeLeaf then
    if w.mayFault then return some {reason := "imported worker can fault"}
    if policy != .noFault && !w.workerSafe then return some {reason := "imported worker lacks concurrent-call permission"}
    if policy == .isolated && !w.isolated then return some {reason := "imported worker is not isolated"}
  else if d.nativeLeaf.isSome then
    if policy == .isolated then return some {reason := "native provider"}
    if policy == .concurrent && !d.threadSafeForeign then return some {reason := "provider lacks threadsafe permission"}
  if policy == .isolated && d.capabilities.used then return some {reason := "protocol authority"}
  if policy != .noFault && d.slots.any (fun s => CallPolicy.nativeInput native s.ty) then
    return some {reason := "storage with an implicit native provider"}
  return none

def CallPolicy.instructionIssue? (policy : CallPolicy) (native : Std.HashSet String)
    (q : CheckedProc) (ins : Instr) (pc : Nat) : Option PolicyViolation :=
  match ins with
  | .step (.call _ ts ..) .. =>
    if policy != .noFault && ts.any (CallPolicy.nativeInput native) then some (PolicyViolation.mk "native type argument" (some pc)) else none
  | .step (.destination _) .. =>
    if policy == .isolated && ins.nonblockingEffect?.isSome then
      some (PolicyViolation.mk "shared destination" (some pc))
    else none
  | .step (.protocol _) .. | .step .choice .. =>
    if policy == .isolated then some (PolicyViolation.mk "protocol or external choice" (some pc)) else none
  | .fault => if q.excludesExplicitFault then none else some (PolicyViolation.mk "reachable fault" (some pc))
  | _ => if (ins.faultArgs []).isSome then some (PolicyViolation.mk "faulting operation" (some pc)) else none

def CheckedProc.violation? (q : CheckedProc) (policy : CallPolicy)
    (native : Std.HashSet String) : Result (Option PolicyViolation) := do
  if let some issue := policy.declarationIssue? native q.decl then return some issue
  return (← q.filterMapReachable (policy.instructionIssue? native q)).head?

private structure RestrictionGraph where
  nativeTypes : Std.HashSet String
  direct : List String
  openMethods : List String
  edges : List (String × String)

private abbrev Edges := List (String × String)

def CallPolicy.collectBodies (policy : CallPolicy) (native : Std.HashSet String) :
    List CheckedProc → List String → Edges → Result (List String × Edges)
  | [], direct, edges => .ok (direct,edges)
  | q :: rest, direct, edges => do
    let reason ← q.violation? policy native
    let calls ← q.callSites
    let name := q.decl.name
    CallPolicy.collectBodies policy native rest (if reason.isSome then name :: direct else direct)
      (calls.map (fun c => (name,c.1)) ++ edges)

def CallPolicy.native (policy : CallPolicy) (p : Checked) :=
  if policy == .noFault then pure {} else nativeTypes p.records

private def Checked.restrictionGraph (p : Checked) (policy : CallPolicy) : Result RestrictionGraph := do
  let native ← policy.native p
  let mut openMethods := []
  let mut edges := []
  for (name, b) in p.methods do
    if !b.hasDefault && b.targets.isEmpty && b.receivers.isEmpty && b.families.isEmpty then
      openMethods := name :: openMethods
    for target in b.targets.map Prod.snd ++ b.receivers.map Prod.snd ++ b.families.map (·.2.target) do
      edges := (name,target) :: edges
  let (direct,allEdges) ← CallPolicy.collectBodies policy native p.procs [] edges
  return ⟨native, direct, openMethods, allEdges⟩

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
def CallRestrictions.witness (r : CallRestrictions) (p : Checked) (policy : CallPolicy)
    (first : ProcInstance) : Result (Option (Proc × List String × PolicyViolation)) := do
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
      return some (q.decl, path.reverse, why)
    for next in (← q.calleesAt selected.types).reverse do
      if r.callEffect next.name next.types == .excluded then pending := (next,path) :: pending
  return none

def CallRestrictions.explain (r : CallRestrictions) (p : Checked) (policy : CallPolicy)
    (first : ProcInstance) : Result String := do
  let some (d,path,why) ← r.witness p policy first | return ""
  let location := why.pc.elim d.location fun i => d.body[i]!.location
  return s!" ({String.intercalate " → " path}, {why.reason} at {location})"

def Checked.faultingProcs (p : Checked) : Result (List String) := do
  return (← p.callRestrictions [] .noFault).names

/-- For the actual checked bodies, admission is preserved by every callee. -/
def CallRestrictions.Closed (r : CallRestrictions) (policy : CallPolicy)
    (procedures : List CheckedProc) : Prop :=
  ∀ q ∈ procedures, q.decl.name ∉ r.blocked →
    q.violation? policy r.nativeTypes = .ok none ∧
    ∃ sites, q.callSites = .ok sites ∧ ∀ c ∈ sites, c.1 ∉ r.blocked

private def Allowed (r : CallRestrictions) (direct : List String) (edges : Edges) :=
  ∀ n, n ∉ r.blocked → n ∉ direct ∧ ∀ m, (n,m) ∈ edges → m ∉ r.blocked

private theorem collect_closed {r : CallRestrictions} {qs : List CheckedProc}
    (built : CallPolicy.collectBodies policy r.nativeTypes qs seeds edges = .ok (direct,graph))
    (accepted : Allowed r direct graph) : Allowed r seeds edges ∧ r.Closed policy qs := by
  induction qs generalizing seeds edges with
  | nil =>
    cases Except.ok.inj built
    exact ⟨accepted,by simp [CallRestrictions.Closed]⟩
  | cons q rest ih =>
    rw [CallPolicy.collectBodies] at built
    obtain ⟨reason, localCheck, next⟩ := Result.bind_ok built
    obtain ⟨sites, callCheck, next⟩ := Result.bind_ok next
    obtain ⟨previous, facts⟩ := ih next
    constructor
    · intro n ok
      obtain ⟨a,b⟩ := previous n ok
      refine ⟨fun bad => a ?_,fun m edge => b m (List.mem_append.mpr (.inr edge))⟩
      split <;> simp [bad]
    · intro d here ok
      rcases List.mem_cons.mp here with first|later
      · subst d
        obtain ⟨a,b⟩ := previous _ ok
        cases reason with
        | some why => simp at a
        | none =>
          refine ⟨localCheck,sites,callCheck,fun c member => b c.1 ?_⟩
          exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,member,rfl⟩))
      · exact facts _ later ok

private theorem sources {p : Checked} (built : p.restrictionGraph policy = .ok g) :
    ∃ edges, CallPolicy.collectBodies policy g.nativeTypes p.procs [] edges = .ok (g.direct,g.edges) := by
  unfold Checked.restrictionGraph at built
  obtain ⟨_,_,built⟩ := Result.bind_ok built
  obtain ⟨_,_,built⟩ := Result.bind_ok built
  obtain ⟨⟨direct,edges⟩,gathered,output⟩ := Result.bind_ok built
  cases Except.ok.inj output
  exact ⟨_,gathered⟩

private theorem graph_result {p : Checked} (issued : p.callRestrictions [] policy = .ok r) :
    ∃ g, p.restrictionGraph policy = .ok g ∧ dependents g.edges (g.openMethods ++ g.direct) = .ok r.names ∧
      r.blocked = .ofList r.names ∧ r.nativeTypes = g.nativeTypes := by
  unfold Checked.callRestrictions at issued
  obtain ⟨graph,built,issued⟩ := Result.bind_ok issued
  obtain ⟨known,solved,issued⟩ := Result.bind_ok issued
  unfold RestrictionGraph.resolve at solved
  obtain ⟨names,found,solved⟩ := Result.bind_ok solved
  cases Except.ok.inj solved
  refine ⟨graph,built,?_⟩
  simp only [pure_bind] at issued
  repeat' first
    | (cases Except.ok.inj issued; exact ⟨found,rfl,rfl⟩)
    | split at issued
    | obtain ⟨_,_,issued⟩ := Result.bind_ok issued

/-- With all dispatches resolved, restrictions originate at local
    violations and propagate through the collected invocation edges. -/
theorem Checked.restrictions_bodies {p : Checked} (concrete : p.methods = [])
    (issued : p.callRestrictions [] policy = .ok r) :
    CallPolicy.native policy p = .ok r.nativeTypes ∧ ∃ seeds edges,
      CallPolicy.collectBodies policy r.nativeTypes p.procs [] [] = .ok (seeds,edges) ∧
      dependents edges seeds = .ok r.names := by
  obtain ⟨g,built,closure,_,ty⟩ := graph_result issued
  rw [ty]
  unfold Checked.restrictionGraph at built
  simp only [concrete,List.forIn_nil,pure_bind] at built
  obtain ⟨_,native,built⟩ := Result.bind_ok built
  obtain ⟨⟨seeds,edges⟩,collected,built⟩ := Result.bind_ok built
  cases Except.ok.inj built
  exact ⟨native,seeds,edges,collected,closure⟩

/-- The name restriction is closed over ordinary reachable calls and
    callbacks even when the graph also has open method dispatch edges. -/
theorem Checked.restrictions_closed {p : Checked} (issued : p.callRestrictions [] policy = .ok r) :
    r.blocked = .ofList r.names ∧ r.Closed policy p.procs := by
  obtain ⟨g,built,closure,names,ty⟩ := graph_result issued
  obtain ⟨initial,run⟩ := sources built
  rw [←ty] at run
  refine ⟨names,(collect_closed run ?_).2⟩
  intro n outside
  have member : ∀ a, a ∈ r.blocked ↔ a ∈ r.names := by
    intro a
    rw [names,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]
  have allowed := unaffected_calls closure (mt (member n).mpr outside)
  exact ⟨fun h => allowed.1 (List.mem_append_right _ h),fun b e => mt (member b).mp (allowed.2 b e)⟩

theorem Checked.callPolicy_closed {p : Checked} (_resolved : p.methods = [])
    (issued : p.callRestrictions [] policy = .ok r) : r.Closed policy p.procs :=
  (Checked.restrictions_closed issued).2


theorem dependents_total {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α) : ∃ names, dependents edges seeds = .ok names := by
  obtain ⟨xs,ok,_⟩ := dependents_least (edges := edges) (seeds := seeds) (allowed := seeds ++ edges.map Prod.fst)
    (fun {_} m => List.mem_append_left _ m)
    (fun a b e _ => List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),e,rfl⟩))
  exact ⟨xs,ok⟩

private theorem bind_total {xs : Result α} {f : α → Result β} (run : ∃ x, xs = .ok x)
    (next : ∀ x, ∃ y, f x = .ok y) : ∃ z, (xs >>= f) = .ok z := by
  obtain ⟨x,rfl⟩ := run
  exact next x

private theorem native_ok (rs : List Record) : ∃ ys, nativeTypes rs = .ok ys := by
  unfold nativeTypes
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · simp only [List.forIn_pure_yield_eq_foldl,pure_bind]
    apply bind_total (dependents_total _ _)
    exact fun _ => ⟨_,rfl⟩

private theorem violation_ok (q : CheckedProc) (sites : q.callSites.isOk) :
    ∃ v, q.violation? policy native = .ok v := by
  unfold CheckedProc.callSites at sites
  cases flow : q.bodyFlow
  · rw [flow] at sites; cases sites
  · unfold CheckedProc.violation?
    simp only [CheckedProc.filterMapReachable,flow,bind,Except.bind,pure,Except.pure]
    repeat' first | exact ⟨_,rfl⟩ | split

private theorem bodies_ok (qs : List CheckedProc) :
    (∃ out, CallPolicy.collectBodies policy native qs direct edges = .ok out) ↔ ∀ q ∈ qs, q.callSites.isOk := by
  induction qs generalizing direct edges with
  | nil => simp [CallPolicy.collectBodies]
  | cons q rest ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨_,hit⟩
      rw [CallPolicy.collectBodies] at hit
      obtain ⟨_,_,more⟩ := Result.bind_ok hit
      obtain ⟨_,sites,more⟩ := Result.bind_ok more
      exact ⟨by rw [sites]; rfl,ih.mp ⟨_,more⟩⟩
    · rintro ⟨yes,all⟩
      obtain ⟨v,ok⟩ := violation_ok (policy := policy) (native := native) q yes
      cases e : q.callSites
      · rw [e] at yes; cases yes
      rw [CallPolicy.collectBodies,ok,e]
      exact ih.mpr all

private theorem graph_ok (p : Checked) :
    (∃ g, p.restrictionGraph policy = .ok g) ↔ ∀ q ∈ p.procs, q.callSites.isOk := by
  have ran : ∃ xs, policy.native p = .ok xs := by
    unfold CallPolicy.native
    split
    · exact ⟨_,rfl⟩
    · exact native_ok _
  obtain ⟨native,ok⟩ := ran
  unfold Checked.restrictionGraph
  rw [ok]
  simp only [List.forIn_pure_yield_eq_foldl,pure_bind,←apply_ite (pure (f := Result)),←apply_ite ForInStep.yield]
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨_,_,more⟩ := Result.bind_ok hit
    obtain ⟨_,origin,_⟩ := Result.bind_ok more
    exact (bodies_ok _).mp ⟨_,origin⟩
  · intro good
    apply bind_total ⟨_,rfl⟩
    intro n
    exact bind_total ((bodies_ok _).mpr good) (fun _ => ⟨_,rfl⟩)

private theorem solved (g : RestrictionGraph) (p : Checked) : ∃ r, g.resolve p [] = .ok r := by
  exact bind_total (dependents_total _ _) (fun _ => ⟨_,rfl⟩)

/-- When inspecting all checked bodies for a policy, restriction
    analysis succeeds exactly when the reachability pass succeeds on each body. -/
theorem Checked.callRestrictions_iff (p : Checked) (policy : CallPolicy) :
    (∃ r, p.callRestrictions [] policy = .ok r) ↔ ∀ q ∈ p.procs, q.callSites.isOk := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨_,run,_⟩ := Result.bind_ok hit
    exact (graph_ok _).mp ⟨_,run⟩
  · intro all
    unfold callRestrictions
    apply bind_total ((graph_ok _).mpr all)
    intro graph
    apply bind_total (solved graph p)
    intro known
    dsimp only
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    apply bind_total (dependents_total _ _)
    intro intrinsic
    exact bind_total (dependents_total _ _) (fun _ => ⟨_,rfl⟩)

end Vive.Core
