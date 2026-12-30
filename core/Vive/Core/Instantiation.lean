import Vive.Core.AdmissionInstances
import Vive.Core.Instantiation.Diagnostic
import Vive.Core.Instantiation.Reader
import Vive.Core.Requirements
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth.Calls
import Vive.Core.ScalarInputs
import Vive.Core.ScalarInputs.Rules

/-! Admit concrete method calls and reject unbounded specialization. -/
namespace Vive.Core

/-- The selected direct callees of one concrete method instance. -/
def Checked.methodCallees (p : Checked) (inst : ProcInstance) (find := p.findProc?)
    (select := p.selectCallees) : Result (List ProcInstance) := do
  let some d := find inst.name | throw s!"unknown procedure '{inst.name}'"
  let callees ← d.calleesAt inst.types
  (select callees).mapError (p.methodError d inst.types)

/-- Defaults and nominal implementations can introduce obligations at the selected type instance. -/
def MethodTable.preparesInstances (methods : MethodTable) : Bool :=
  methods.any fun (_, b) => b.hasDefault || !b.receivers.isEmpty || !b.families.isEmpty

/-- An editable type parameter can become a scalar. A method's selected
    implementation can preserve more inputs than its signature promises. -/
private def abstractInput (d : Proc) (s : Slot) :=
  s.live && (if s.ty matches .var _ then d.isMethod || !ScalarInputs.scalarType d s.ty
             else d.isMethod && s.ty.isScalar)

/-- Substitution can turn a shared loan into a destination grant. -/
private def dependentLoan (d : Proc) :=
  let loan := fun (s : Slot) => match s.ty with
    | .ref t | .slice t => !TypeGrowth.isGround t
    | _ => false
  !d.params.isEmpty && (d.locals.any loan || d.args.any loan) && d.args.any (fun s => s.live && s.ty.owns)

def Checked.arenaReads? (p : Checked) : Option StorageInputs.Arenas :=
  if p.procs.any (dependentLoan ·.decl) then some (.ofChecked p) else none

/-- Distinct bare parameters only rename the worker's own parameters. -/
def TypeBindings.narrows (types : List Ty) :=
  match types with
  | [] | [.var _] => false
  | _ => !types.all (· matches .var _) || !allDistinct types

/-- A fixed type argument can start instance admission. Helpers and foreign
    callbacks can forward its type arguments to other procedures. -/
private def calledGenerics (p : Checked) : Std.HashSet String := Id.run do
  let mut hasRoot := false
  let mut names := {}
  for q in p.procs do
    let .ok flow := q.bodyFlow | continue
    let sites := if flow.allReachable then flow.calls else q.unreachableGenerics ++ flow.calls
    for (name,ts) in sites do
      unless ts.isEmpty do
        hasRoot := hasRoot || q.decl.params.isEmpty || ts.any TypeGrowth.isGround
        names := names.insert name
  return if hasRoot then names else {}

/-- An opaque caller needs the permissions that a public worker can
    acquire by forwarding a scalar through an abstract input. -/
def Checked.maySpecializeReads (p : Checked) : Bool :=
  let calls := deferredIndex fun _ =>
    if p.procs.any (fun q => !q.decl.isPrivate && q.code.any (· matches .step (.call ..) ..))
    then calledGenerics p else {}
  p.procs.any fun q => !q.decl.params.isEmpty && q.decl.args.any (abstractInput q.decl) &&
    calls.get.contains q.decl.name

/-- Collect reads, including literals, projections and shared actuals.
    An arena can require a read check in the worker even if the caller can edit it. -/
private def readDemands (q : CheckedProc) (arena : Option StorageInputs.Arenas := none)
    (selecting := false) : List (ProcInstance × Nat) :=
  let slots := deferredIndex fun _ => (ValueInputs.bodyScope q.decl).slots.toArray
  let first := if arena.isSome then 0 else q.decl.requiredReadOnly.foldl min q.decl.args.length
  (ScalarInputs.candidateCalls q first).flatMap fun ⟨_,site,args,distinct⟩ =>
    let declared := args.zipIdx.filter fun x => q.decl.requiredReadOnly.contains x.1
    let actuals := ScalarInputs.candidateArguments slots.get q.decl.args.length args distinct
    let read (slot i : Nat) : Option (ProcInstance × Nat) :=
      let ty := slots.get[slot]!.ty
      if ty.isScalar || (selecting && ty.owns) then some (site,i) else none
    let reads := declared.filterMap (fun (s,i) => read s i) ++ actuals.filterMap (fun a => read a.slot a.position)
    arena.elim reads fun stored => reads ++ args.zipIdx.filterMap fun (slot,i) =>
      let ty := slots.get[slot]!.ty
      if ty.owns && stored.contains ty then some (site,i) else none

private structure InputUses where
  calls : Thunk (FormalPlan.Uses ProcInstance)
  allowed : Nat → Bool

/-- Calls at many sites can ask for the same abstract permission. -/
private def inputQuery (n : Nat) (allowed : Nat → Bool) : {query : Nat → Bool // query = allowed} :=
  let checks := deferredIndex fun _ => Array.ofFn fun i : Fin n => deferredIndex fun _ => allowed i
  let query := fun i => match checks.get[i]? with
    | some check => check.get
    | none => allowed i
  ⟨query, by
    funext i
    by_cases h : i < n <;> simp [query,checks,deferredIndex,Thunk.get,Array.getElem?_ofFn,h]⟩

/-- Index each declaration with its deferred scalar permissions. -/
private def readTable {p : Checked} (reader : ScalarInputs.Reader p) :=
  deferredIndex fun _ => p.indexByName fun q => (q.decl,deferredIndex fun _ =>
    reader.withInputs q fun allowed =>
      InputUses.mk (Thunk.mk fun _ => ScalarInputs.bodyUses q) (inputQuery q.decl.args.length allowed).val)

private def unresolvedRead (p : Checked) :=
  let uses := readTable (p := p) {}
  p.procs.any fun q => (readDemands q).any fun (site,i) =>
    (uses.get[site.name]?).any fun (_,worker) => !worker.get.allowed i

/-- An override of the requested tuple or its forwarded worker
    can change the selected body. -/
def MethodReader.selectPattern (methods : MethodReader) (req : ProcInstance) : Result ProcInstance := do
  let target ← methods.selectMethod req
  let certain := fun i => AdmissionInstances.fixedChoice methods.lookup i false
  unless certain req && (target == req || certain target) do throw "open override"
  return AdmissionInstances.canonical target

/-- Open type arguments may leave every slot and selection fixed.
    An optional alias must also have all its reachable implementations. -/
def ScalarInputs.Reader.fixedForReads {p : Checked} (reader : ScalarInputs.Reader p)
    (site : ProcInstance) (growing := deferredIndex fun _ => p.unreachableGrowth) : Bool := Id.run do
  if site.types.all TypeGrowth.isGround then return true
  unless TypeBindings.narrows site.types do return false
  let methods := p.methodReader 1
  let select := methods.selectPattern
  let .ok root := select site | return false
  unless TypeBindings.narrows root.types do return false
  let closed := root.reachableFrom fun inst => do
    let some q := reader.context.val.find? inst.name | throw "unknown procedure"
    if q.decl.isMethod then throw inst.unbound
    if inst.types.all TypeGrowth.isGround then return ← methods.select (← q.calleesAt inst.types)
    let bindings := q.decl.params.zip inst.types
    let fixed := fun (t : Ty) => TypeGrowth.isGround (t.subst bindings)
    unless q.decl.slots.all (fixed ·.ty) && q.implicitForgets.all (fixed ·.2) do throw "open worker frame"
    -- Ground unreachable calls are checked by input position below.
    let openSites := q.unreachableGenerics.filter fun (_,ts) => !ts.all fixed
    if openSites.any (fun (name,ts) => growing.get.contains (inst.name,⟨name,ts⟩)) then
      throw "unbounded scalar forwarding"
    (ProcInstance.atSites (openSites ++ (← q.callSites)) bindings).mapM select
  return closed.isOk

/-- Methods can also change the permission on a plain owner. -/
def ScalarInputs.instanceInput (stored : StorageInputs.Arenas) (selecting : Bool) (ty : Ty) :=
  ty.isScalar || (ty.owns && (selecting || stored.contains ty))

/-- A proved read of a bare formal still needs an instance for storage. -/
inductive ScalarInputs.ReadCheck where
  | always
  | never
  | unlessScalar (parameter : Nat)

/-- Share the worker index and the checks on each formal across requests
    that may need to be tried independently. -/
structure ScalarInputs.ReadVisits where
  check : String → Nat → ScalarInputs.ReadCheck
  needsBody : String → Ty → Nat → Bool
  roots : List (ProcInstance × Nat) → List ProcInstance

/-- Open helpers forward through the finite set of written calls. For
    an instance, follow input positions across unreachable calls only
    when admission can check the corresponding finite typed bodies. -/
def ScalarInputs.Reader.readVisits {p : Checked} (reader : ScalarInputs.Reader p)
    (prior : List ProcInstance := []) (known := Std.HashSet.ofList prior)
    (hasUnreachable := p.procs.any (!·.unreachableGenerics.isEmpty)) : ScalarInputs.ReadVisits :=
  let uses := readTable reader
  let growing := deferredIndex fun _ => p.unreachableGrowth
  let next := fun (name : String) (i : Nat) =>
    ((uses.get[name]?.bind fun (_,worker) => worker.get.calls.get[i]?.join).getD [])
  let demand := fun (u : ProcInstance × Nat) => (u.1,some u.2)
  let check := fun (name : String) (i : Nat) =>
    (uses.get[name]?).elim ScalarInputs.ReadCheck.never fun (d,worker) =>
      let s := d.args[i]!
      if ScalarInputs.scalarCandidate d i s && worker.get.allowed i then
        if ScalarInputs.scalarType d s.ty then .never
        else if let .var n := s.ty then .unlessScalar (d.params.idxOf n)
        else .always
      else .always
  let needed := fun (site : ProcInstance) (i : Nat) => match check site.name i with
    | .always => true
    | .never => false
    | .unlessScalar k => !site.types[k]!.isScalar
  let stored := StorageInputs.Arenas.ofChecked p
  let eligible := ScalarInputs.instanceInput stored (!p.methods.isEmpty)
  let owners := deferredIndex fun _ => StorageInputs.checked p (.forLoans p)
  let ctx := reader.context.val
  let choice := fun site => ctx.methods.get.read.choice site ProcedureBindings.fixedReceiver?
  -- Ground calls select the same body independently of the caller.
  -- Only open choices can require another owner specialization here.
  let forward := fun ((name,i) : ScalarInputs.Formal) =>
    (next name i).filterMap fun (site,j) =>
      if site.types.all TypeGrowth.isGround then none else
      let target := ((choice site).resolve site).toOption.getD site
      some (target.name,j)
  let needsBody := fun (name : String) (ty : Ty) (i : Nat) =>
    !ty.owns || stored.contains ty ||
    let scope := (ScalarInputs.Frontier.closure ctx forward (name,i)).1
    !scope.all (StorageInputs.permits owners.get)
  let required := fun (site : ProcInstance) => (ctx.find? site.name).elim [] fun q =>
    let bindings := q.decl.params.zip site.types
    q.decl.requiredReadOnly.filterMap fun i =>
      if eligible (q.decl.args[i]!.ty.subst bindings) then some (site,some i) else none
  let roots := fun (reads : List (ProcInstance × Nat)) => Id.run do
    let methods := p.methodReader reads.length
    let entries := reads.map demand ++ if hasUnreachable then prior.flatMap required else []
    let callees := fun site => p.methodCallees site ctx.find? methods.select
    let visit := fun (site,pos) => Id.run do
      -- With no input position, visit the selected worker's own read
      -- obligations and its executable callees.
      let some i := pos | do
        if known.contains site then return ([],none)
        let active := (callees site).toOption.getD []
        return (required site ++ active.map (·,none),none)
      let fixed := reader.fixedForReads site growing
      let openDeps := if fixed && (hasUnreachable || site.types.all TypeGrowth.isGround) then [] else
        match choice site with
        | .forward worker => [(worker,pos)]
        | _ => (next site.name i).map demand
      unless fixed do return (openDeps,none)
      let .ok target := methods.selectMethod site | return (openDeps,none)
      let some q := ctx.find? target.name | return (openDeps,none)
      let bindings := q.decl.params.zip target.types
      let ty := q.decl.args[i]!.ty.subst bindings
      let need := needed site i && needsBody target.name ty i
      let root := if need && !site.types.isEmpty then some (site,target,ty.owns) else none
      unless hasUnreachable do return (openDeps,root)
      let deps := (next target.name i).filterMap fun ((child,j) : ProcInstance × Nat) =>
        if growing.get.contains (target.name,child) then none
        else some (child.subst bindings,some j)
      return (if need && !known.contains target then (target,none) :: deps else deps,root)
    let collect := fun (seen,roots) (_,request) => Id.run do
      let some (site,target,owner) := request | return (seen,roots)
      -- An optional owner instance can still lack a binding.
      if seen.contains site || (owner && !(target.reachableFrom callees).isOk) then return (seen,roots)
      return (seen.insert site,target :: roots)
    let called := Analysis.Reachable.foldFromRoots entries visit (fun row => .ok row.1) collect (known,[])
    return (called.toOption.map (·.value.2.reverse)).getD []
  {check,needsBody,roots}

private def requestedInstances (p : Checked) (earlier : Result (List ProcInstance)) : List ProcInstance := Id.run do
  let .ok prior := earlier | return []
  let known := deferredIndex fun _ => Std.HashSet.ofList prior
  let reader : ScalarInputs.Reader p := {}
  -- In a leaf, substitution can reveal a scalar input or a loan
  -- that grants access to a stored destination arena.
  let dependsOnTypes := fun name => (reader.context.val.find? name).any fun q =>
    q.decl.args.any (abstractInput q.decl) || dependentLoan q.decl || q.code.any (· matches .step (.call ..) ..) ||
      (reader.context.val.methods.get.read.lookup name).isSome
  let hasUnreachable := p.procs.any (!·.unreachableGenerics.isEmpty)
  -- Reuse ordinary instances when they cover the unreachable sites too.
  let missing := fun (site : ProcInstance) => (reader.context.val.find? site.name).any fun q =>
    q.unreachableGenerics.any fun (name,ts) =>
      !known.get.contains (.ofCall name ts (q.decl.params.zip site.types))
  unless (hasUnreachable && prior.any missing) || p.procs.any (fun q => !q.decl.params.isEmpty && q.code.any fun ins =>
    match ins with
    | .step (.call name ts ..) .. => !ts.isEmpty && reader.fixedForReads ⟨name,ts⟩ &&
        !known.get.contains ⟨name,ts⟩ && dependsOnTypes name
    | _ => false) do return []
  let arena := p.arenaReads?
  let reads := p.procs.flatMap fun q =>
    if !hasUnreachable && q.decl.params.isEmpty then [] else readDemands q arena (!p.methods.isEmpty)
  return (reader.readVisits prior known.get hasUnreachable).roots reads

def Checked.ordinaryRoots (p : Checked) := p.procs.filterMap fun q =>
  if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none

private abbrev visitRoots (p : Checked) (roots : List ProcInstance) :=
  let reader := p.instanceReader
  let methods := p.methodReader roots.length
  ProcInstance.reachableFromRoots roots (fun inst => p.methodCallees inst reader.find? methods.select)

@[inline] private def additionalRoots (p : Checked) (earlier : Result (List ProcInstance)) :=
  let reader := p.instanceReader
  (requestedInstances p earlier).filter fun i =>
    (reader.find? i.name).any fun q => !q.decl.params.isEmpty

/-- Only named generic bodies add to the ordinary entries. -/
def Checked.methodRoots (p : Checked) : List ProcInstance :=
  p.ordinaryRoots ++ additionalRoots p (visitRoots p p.ordinaryRoots)

theorem Checked.ordinary_subset (p : Checked) : p.ordinaryRoots ⊆ p.methodRoots :=
  fun _ h => List.mem_append_left _ h

/-- A nominal with a native provider can be a dispatch key without
    occupying any worker slot. In that case the worker's checked frame,
    not the presence of an unrelated override, decides permission. -/
private def Checked.needsWorkerFrames (p : Checked) : Bool :=
  !p.methods.preparesInstances && Requirements.hasWorkers p &&
    let native := CallPolicy.Storage.resolve p.records
    let uses := fun (ts : List Ty) => ts.any (CallPolicy.nativeInput native)
    p.procs.any fun q => q.decl.callback.any (uses ·.2) || q.code.any fun
      | .step (.call _ ts ..) .. => uses ts
      | _ => false

/-- Generic calls can forward loans. For scalar inputs, the concrete
    instance also determines whether a read or the original of a private
    copy is preserved. -/
def Checked.needsLogicalInstances (p : Checked) : Bool :=
  let captured := p.procs.any (·.decl.callbackLoans)
  let workers := deferredIndex fun _ => p.needsWorkerFrames
  -- Numeric templates can prove reads through the original call graph.
  -- Shared actuals and storage can acquire new obligations at an instance.
  let scalarGraph := deferredIndex fun _ => p.procs.all fun q =>
    q.decl.params.isEmpty || (q.decl.slots.all (fun s => ScalarInputs.scalarType q.decl s.ty) &&
      q.code.all fun ins => match ins with
        | .step (.call _ _ args _) .. => allDistinct args
        | _ => true)
  let reader := ScalarInputs.Forwarding.indexed p
  let declared := p.procs.any fun q =>
    !q.decl.params.isEmpty && (captured || !q.decl.valueInputs.isEmpty ||
      let args := q.decl.args.toArray
      q.decl.requiredReadOnly.any fun i => (args[i]?).any fun s =>
        (s.ty matches .var _) && (!scalarGraph.get || !ScalarInputs.templateRead p q i reader))
  declared ||
  -- Defaults and nominal methods already request the full traversal.
  let calls := deferredIndex fun _ => if p.methods.preparesInstances then {} else calledGenerics p
  let unresolved := deferredIndex fun _ => unresolvedRead p
  -- A generic loan can change a retained read when the owner or
  -- a type argument exposes the arena.
  let arena := deferredIndex fun _ => Id.run do
    let stored := (StorageInputs.Arenas.ofChecked p).contains
    let applied := deferredIndex fun _ =>
      p.procs.any fun q => (q.unreachableGenerics ++ q.callSites.toOption.getD []).any fun (_,ts) => ts.any stored
    let mut seen : Std.HashSet Ty := {}
    for q in p.procs do
      if q.decl.requiredReadOnly.isEmpty then continue
      let args := q.decl.args.toArray
      for i in q.decl.requiredReadOnly do
        let some s := args[i]? | continue
        unless s.ty.owns && !seen.contains s.ty do continue
        if stored s.ty || (!TypeGrowth.isGround s.ty && applied.get) then return true
        seen := seen.insert s.ty
    return false
  p.procs.any fun q => !q.decl.params.isEmpty &&
    (workers.get || (q.decl.args.any (abstractInput q.decl) && calls.get.contains q.decl.name && unresolved.get) ||
     (dependentLoan q.decl && arena.get && calls.get.contains q.decl.name))

private abbrev allInstances (p : Checked) := visitRoots p p.methodRoots

/-- Reuse the traversal from ordinary entries when it covers every read. -/
@[inline] private def reusedInstances (p : Checked) :=
  let ordinary := p.ordinaryRoots
  let earlier := visitRoots p ordinary
  let extra := additionalRoots p earlier
  if extra.isEmpty then earlier else visitRoots p (ordinary ++ extra)

@[csimp] private theorem allInstances_eq : allInstances = reusedInstances := by
  funext p
  unfold allInstances Checked.methodRoots reusedInstances
  cases h : additionalRoots p (visitRoots p p.ordinaryRoots) <;> simp [h]

/-- Generic methods can remain abstract in a library. Every ordinary concrete
    caller must have implementations for its reachable concrete instances. Logical
    scalar obligations also visit ordinary generic instances without methods. -/
@[inline] def Checked.methodInstances (p : Checked) (visitOrdinary := p.needsLogicalInstances) : Result (List ProcInstance) := do
  if p.methods.isEmpty && !visitOrdinary then return []
  allInstances p

/-- A receiver implementation can contribute a growing arc. Match the
    same candidate calls used for admission. -/
private def growthError (p : Checked) (e : TypeGrowth.Edge) : String := Id.run do
  let some caller := p.findProc? e.src.1 | return TypeGrowth.why e
  let some callee := p.findProc? e.dst.1 | return TypeGrowth.why e
  let contributes := fun (call : TypeGrowth.Call) =>
    call.1 == e.dst.1 && (TypeGrowth.add [] e.src.1 call.1 callee.decl.params call.2).contains e
  let pc := caller.firstCall? [] fun req pc =>
    if (TypeGrowth.recipes p (req.name,req.types)).any contributes then some pc else none
  let source := {e with src := (caller.decl.sourceName,e.src.2), dst := (callee.decl.sourceName,e.dst.2)}
  return s!"{caller.callLocation pc}: {TypeGrowth.why source}"

/-- Inlining lets admission share the procedure index with `methodInstances`. -/
@[inline] def finiteNativeInstantiations (p : Checked) : Result Unit := do
  TypeGrowth.check (← p.nativeEdges) (growthError p)

end Vive.Core
