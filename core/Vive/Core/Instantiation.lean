import Vive.Core.Instantiation.Diagnostic
import Vive.Core.Instantiation.Reader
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
private def narrows (types : List Ty) :=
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

/-- Collect scalar reads, including literals, projections and shared actuals.
    An arena can require a read check in the worker even if the caller can edit it. -/
private def readDemands (q : CheckedProc) (arena : Option StorageInputs.Arenas := none) : List (ProcInstance × Nat) :=
  let slots := deferredIndex fun _ => (ValueInputs.bodyScope q.decl).slots.toArray
  let first := if arena.isSome then 0 else q.decl.requiredReadOnly.foldl min q.decl.args.length
  (ScalarInputs.candidateCalls q q.decl.slotCount first).flatMap fun (_,site,args) =>
    let declared := args.zipIdx.filter fun x => q.decl.requiredReadOnly.contains x.1
    let actuals := ScalarInputs.candidateArguments slots.get q.decl.args.length args
    let reads := (declared ++ actuals).filterMap fun (slot,i) =>
      if slots.get[slot]!.ty.isScalar then some (site,i) else none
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

/-- Prepare each demanded worker once, including its scalar write footprint. -/
private def readTable {p : Checked} (reader : ScalarInputs.Reader p) :=
  deferredIndex fun _ => p.indexByName fun q => deferredIndex fun _ =>
    reader.withInputs q fun allowed =>
      InputUses.mk (Thunk.mk fun _ => ScalarInputs.bodyUses q) (inputQuery q.decl.args.length allowed).val

private def unresolvedRead (p : Checked) :=
  let uses := readTable (p := p) {}
  p.procs.any fun q => (readDemands q).any fun (site,i) =>
    (uses.get[site.name]?).any fun worker => !worker.get.allowed i

/-- Open type arguments may leave every slot and selection fixed.
    An optional alias must also have all its reachable implementations. -/
def ScalarInputs.Reader.fixedForReads {p : Checked} (reader : ScalarInputs.Reader p)
    (site : ProcInstance) (growing := deferredIndex fun _ => p.unreachableGrowth) : Bool := Id.run do
  if site.types.all TypeGrowth.isGround then return true
  unless narrows site.types do return false
  let methods := p.methodReader 1
  let openOverride := fun (i : ProcInstance) =>
    !i.types.all TypeGrowth.isGround && (methods.lookup i.name).any (·.mayOverride i.types)
  let select := fun req => do
    let target ← methods.selectMethod req
    -- A receiver's alias is also visible to direct calls of its worker.
    if openOverride req || (target != req && openOverride target) then throw "open override"
    return target
  let .ok root := select site | return false
  unless narrows root.types do return false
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

/-- Substitution can change read permissions on scalars and arena owners. -/
def ScalarInputs.instanceInput (stored : StorageInputs.Arenas) (ty : Ty) :=
  ty.isScalar || (ty.owns && stored.contains ty)

/-- A proved read of a bare formal still needs an instance for storage. -/
inductive ScalarInputs.ReadCheck where
  | always
  | never
  | unlessScalar (parameter : Nat)

/-- Share the worker index and the checks on each formal across requests
    that may need to be tried independently. -/
structure ScalarInputs.ReadVisits where
  check : String → Nat → ScalarInputs.ReadCheck
  roots : List (ProcInstance × Nat) → List ProcInstance

/-- Open helpers forward through the finite set of written calls. For
    an instance, follow input positions across unreachable calls only
    when admission can check the corresponding finite typed bodies. -/
def ScalarInputs.Reader.readVisits {p : Checked} (reader : ScalarInputs.Reader p)
    (prior : List ProcInstance) (known : Std.HashSet ProcInstance) (hasUnreachable : Bool) :
    ScalarInputs.ReadVisits :=
  let uses := readTable reader
  let growing := deferredIndex fun _ => p.unreachableGrowth
  let next := fun (name : String) (i : Nat) =>
    ((uses.get[name]?.bind fun worker => worker.get.calls.get[i]?.join).getD [])
  let demand := fun (u : ProcInstance × Nat) => (u.1,some u.2)
  let check := fun (name : String) (i : Nat) => Id.run do
    let some q := reader.context.val.find? name | return ScalarInputs.ReadCheck.never
    let s := q.decl.args[i]!
    unless ScalarInputs.scalarCandidate q.decl i s && (uses.get[name]?).any (·.get.allowed i) do
      return .always
    if ScalarInputs.scalarType q.decl s.ty then return .never
    if let .var n := s.ty then return .unlessScalar (q.decl.params.idxOf n)
    return .always
  let needed := fun (site : ProcInstance) (i : Nat) => match check site.name i with
    | .always => true
    | .never => false
    | .unlessScalar k => !site.types[k]!.isScalar
  let eligible := ScalarInputs.instanceInput (.ofChecked p)
  let required := fun (site : ProcInstance) => (reader.context.val.find? site.name).elim [] fun q =>
    let bindings := q.decl.params.zip site.types
    q.decl.requiredReadOnly.filterMap fun i =>
      if eligible (q.decl.args[i]!.ty.subst bindings) then some (site,some i) else none
  let roots := fun (reads : List (ProcInstance × Nat)) => Id.run do
    let methods := p.methodReader reads.length
    let entries := reads.map demand ++ if hasUnreachable then prior.flatMap required else []
    let called := Analysis.Reachable.reachableFromRoots entries fun (site,pos) => do
      -- With no input position, visit a newly selected worker's own
      -- read obligations and its reachable callees.
      let some i := pos | do
        if known.contains site then return []
        let active := (p.methodCallees site reader.context.val.find? methods.select).toOption.getD []
        return required site ++ active.map (·,none)
      let typed := if hasUnreachable then reader.fixedForReads site growing else site.types.all TypeGrowth.isGround
      unless typed do
        match (methods.lookup site.name).map (·.choose site.types ProcedureBindings.fixedReceiver?) with
        | some (MethodChoice.forward worker) => return [(worker,pos)]
        | _ => return (next site.name i).map demand
      unless hasUnreachable do return []
      let .ok selected := methods.selectMethod site | return []
      let some q := reader.context.val.find? selected.name | return []
      let bindings := q.decl.params.zip selected.types
      let deps := (next selected.name i).filterMap fun (child,j) =>
        if growing.get.contains (selected.name,child) then none
        else some (child.subst bindings,some j)
      return if !known.contains selected && needed site i then (selected,none) :: deps else deps
    let mut seen := known
    let mut roots := []
    for (site,pos) in called.toOption.getD [] do
      let some i := pos | continue
      if seen.contains site || site.types.isEmpty || !reader.fixedForReads site growing || !needed site i then continue
      if let .ok target := methods.selectMethod site then
        -- An unused template or an unreachable call can still lack a binding.
        -- Only add an optional arena instance when its callees are available.
        let q := (reader.context.val.find? target.name).get!
        let ty := q.decl.args[i]!.ty.subst (q.decl.params.zip target.types)
        if ty.owns && !(p.instanceReader.instancesFrom [target]).isOk then continue
        seen := seen.insert site
        roots := target :: roots
    return roots.reverse
  {check,roots}

def ScalarInputs.Reader.instancesForReads {p : Checked} (reader : ScalarInputs.Reader p)
    (reads : List (ProcInstance × Nat)) (prior : List ProcInstance := [])
    (known := Std.HashSet.ofList prior) (hasUnreachable := p.procs.any (!·.unreachableGenerics.isEmpty)) :
    List ProcInstance := (reader.readVisits prior known hasUnreachable).roots reads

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
    if !hasUnreachable && q.decl.params.isEmpty then [] else readDemands q arena
  return reader.instancesForReads reads prior known.get hasUnreachable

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

/-- Generic calls can forward loans. For scalar inputs, the concrete
    instance also determines whether a read or the original of a private
    copy is preserved. -/
def Checked.needsLogicalInstances (p : Checked) : Bool :=
  let captured := p.procs.any (·.decl.callbackLoans)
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
        (s.ty matches .var _) && (!scalarGraph.get || !ScalarInputs.preserves p q i reader))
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
    ((q.decl.args.any (abstractInput q.decl) && calls.get.contains q.decl.name && unresolved.get) ||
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
