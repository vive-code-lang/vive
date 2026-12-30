-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import Vive.Compiler.Package.Memo
import Vive.Frontend.Linked
import Vive.Core.Check
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.EffectSummary

/-! Check one package against its imported workers and publish the
    declarations, ABI facts and dependency reads used by its clients. -/
namespace Vive.Compiler.Package
open Core Lean

/-- A replaced call still depends on its original dispatch key. Even an
    unreachable instruction can impose input permissions during admission. -/
private def bindingReads (q : CheckedProc) (methods : MethodTable) : List (String × List Ty) := Id.run do
  if methods.isEmpty || q.decl.body.isEmpty then return []
  let mut keys := []
  for ins in q.code, pc in [:q.code.size] do
    if let .step (.call target ..) .. := ins then
      if let some key := selectedMethod? q methods pc target then keys := key :: keys
  return keys

private def bindingCallers (p : Checked) (roots : List String) : Std.HashSet String :=
  if roots.isEmpty then {} else
    let edges := p.procs.flatMap fun q => (calls q).map (q.decl.name,·)
    Dependents.members (edges ++ (CallPolicy.Methods.collect p.methods).2) roots

/-- A consumer can extend a method or policy. Registered owner-only
    overrides also affect selections but do not open a worker. -/
def externalBindings (p : Checked) (owned := false) : Std.HashSet String :=
  let imports := p.procs.filterMap fun q =>
    if q.decl.isMethod || q.decl.policyDefault then some q.decl.name else none
  bindingCallers p (if owned then CallPolicy.Methods.choices p.methods ++ imports else imports)

/-- A saved-word bank can change in a later policy or in a registered
    specialization even if its ordinary default uses no bank. -/
def bankedChoices (p : Checked) (external : Std.HashSet String) (banked : String → Bool) : Std.HashSet String :=
  let roots := p.methods.filterMap fun (n,b) =>
    if !external.contains n && b.targets.any (banked ·.2) then some n else none
  if roots.isEmpty then external else external.union (bindingCallers p roots)

private def policySite? (methods : MethodReader) (external : Std.HashSet String)
    (site : ProcInstance) : Option ProcInstance := do
  guard (external.contains site.name && TypeBindings.narrows site.types)
  let actual ← (methods.selectPattern site).toOption
  guard !actual.types.isEmpty
  return actual

/-- Include actual selections through a generic, including a private implementation
    whose obligation or effects can change independently of the method header. -/
private def reads (p : Checked) (members : List Member) (calls : Std.HashSet ProcInstance) :
    Result (List String × List (String × List Ty) × List (String × Option Ty)) := do
  let reader : ScalarInputs.Reader p := {}
  let methods := p.methodReader members.length
  let external := deferredIndex fun _ => externalBindings p true
  let growing := deferredIndex fun _ => p.unreachableGrowth
  -- An empty tuple visits the written declaration. Concrete instances
  -- also observe the selected workers, even at dormant input checks.
  let visit := fun (inst : ProcInstance) =>
    let q := (reader.context.val.find? inst.name).get!
    let symbolic := inst.types.isEmpty && !q.decl.params.isEmpty
    let dormant := q.unreachableCalls fun n ts _ =>
      inst.types.isEmpty || !growing.get.contains (inst.name,ProcInstance.mk n ts)
    let params := q.decl.params.zip inst.types
    let sites := q.callSites.map fun live => ProcInstance.atSites (live ++ dormant) params
    (inst.name,symbolic,sites,ProcInstance.atSites (bindingReads q p.methods) params)
  let follow := fun (_,symbolic,sites,_) => do
    let rows ← sites
    let named := rows.map fun a => ProcInstance.mk a.name []
    if p.methods.isEmpty then return named
    -- An unused template can require a concrete read. Other dormant
    -- selections need not have a binding until their inputs are checked.
    return named ++ rows.filterMap fun a =>
      if a.types.isEmpty then none
      else if symbolic && !reader.fixedForReads a growing then
        if TypeBindings.narrows a.types then policySite? methods external.get a else none
      else (methods.selectMethod a).toOption.map AdmissionInstances.canonical
  let roots := members.map fun m => ProcInstance.mk m.signature.name []
  let seen ← Analysis.Reachable.foldFromRoots roots visit follow (fun xs row => row :: xs) []
  -- A closed host callback may already call the selected private worker.
  -- Its signature retains the method and operands read from the supplier.
  let mut applications := calls
  for m in members do
    if let some (name,types) := m.signature.callback then
      unless types.isEmpty do applications := applications.insert ⟨name,types⟩
  for (_,_,sites,keys) in seen.value do
    for a in keys ++ (← sites) do
      unless a.types.isEmpty do applications := applications.insert a
  let mut overrides : Std.HashSet (String × Option Ty) := {}
  for a in applications do
    let some row := methods.lookup a.name | continue
    let ground := a.types.all TypeGrowth.isGround
    if row.hasDefault then
      if !ground then overrides := overrides.insert (a.name,none)
    else if let .forward worker := row.choose a.types ProcedureBindings.receiverTarget? none then
      if !ground then
        -- Either declaration can acquire a competing exact tuple.
        overrides := (overrides.insert (a.name,a.types.head?)).insert (worker.name,none)
      else if (row.targets.lookup a.types).isNone then
        applications := applications.insert worker
  return (Analysis.unique (seen.value.map Prod.fst),applications.toList.map (fun a => (a.name,a.types)),overrides.toList)

/-- The instance roots and their exact checked projection. -/
structure ReadSelection (p : Checked) where
  instances : List ProcInstance
  graph : Checked
  prepared : ∃ visits origins,
    AdmissionInstances.prepare p instances (p.procs.map (·.decl)) = .ok (graph,visits,origins)

private def selectReads? (p : Checked) (known roots : List ProcInstance) : Option (ReadSelection p) := do
  let more ← (p.instancesFrom roots).toOption
  let instances := Analysis.unique (known ++ more)
  guard (CallEnvironment.checkCallbacks p instances).isOk
  guard (Core.Requirements.checkInstances p instances).isOk
  match h : AdmissionInstances.prepare p instances (p.procs.map (·.decl)) with
  | .error _ => none
  | .ok (graph,visits,sources) =>
    guard (ScalarInputs.checkUses graph sources).isOk
    guard (CallEnvironment.checkLoans p graph instances visits).isOk
    guard (Core.Requirements.infer graph visits).isOk
    return ⟨instances,graph,visits,sources,h⟩

/-- A dormant call can preserve a public input at a concrete type.
    Visiting the worker may itself require other reads. -/
private def dormantReads? (p : Checked) : Option (ReadSelection p) := do
  guard (p.procs.any fun q => !q.unreachableGenerics.isEmpty)
  guard (!p.methods.isEmpty || p.maySpecializeReads)
  let reads := Analysis.unique <| p.procs.flatMap fun q =>
    if q.decl.isPrivate || !q.decl.params.isEmpty then [] else
    let calls := deferredIndex fun _ => ScalarInputs.bodyUses q
    q.decl.args.zipIdx.flatMap fun (s,i) =>
      if s.live && (s.ty.isScalar || (!p.methods.isEmpty && StorageInputs.eligible q.decl s)) &&
          !q.decl.requiredReadOnly.contains i
      then (calls.get[i]?.join).getD [] else []
  guard !reads.isEmpty
  let reader : ScalarInputs.Reader p := {}
  let discover := (reader.readVisits [] {} true).roots
  let conflicts := deferredIndex fun _ => StorageInputs.directReadConflicts p
  let invalid := fun (a : ProcInstance) => (conflicts.get[a.name]?).any (· a.types)
  let groups := reads.filterMap fun r =>
    let roots := discover [r]
    if roots.isEmpty || roots.any invalid then none else some roots
  guard !groups.isEmpty
  let initial ← (p.methodInstances true).toOption
  let remaining := fun (known roots : List ProcInstance) =>
    let set := Std.HashSet.ofList known
    roots.filter (!set.contains ·)
  let extra := remaining initial (Analysis.unique groups.flatten)
  guard !extra.isEmpty
  if let some selected := selectReads? p initial extra then return selected
  guard !groups.tail.isEmpty
  -- Failure of one request leaves independent input grants available.
  let mut good : Option (ReadSelection p) := none
  for roots in groups do
    let known := good.elim initial (·.instances)
    let more := remaining known roots
    if more.isEmpty then continue
    if let some selected := selectReads? p known more then good := some selected
  good

/-- For call effects, unrelated frame types can remain symbolic. Follow
    written applications which narrow an open dispatch, leaving any
    unselected overrides on the original declaration. -/
private def policyInstances? (p : Checked) (external : Std.HashSet String) :
    Option (List ProcInstance) := do
  guard !external.isEmpty
  let methods := p.methodReader external.size
  let select := policySite? methods external
  let roots := p.procs.flatMap fun q =>
    if q.decl.params.isEmpty || !external.contains q.decl.name then [] else
      ((q.calleesAt []).toOption.getD []).filterMap select
  guard !roots.isEmpty
  let byName := p.proceduresByName
  (ProcInstance.reachableFromRoots roots fun inst => do
    return (← byName[inst.name]!.calleesAt inst.types).filterMap select).toOption

abbrev visitsOrdinary (p : Checked) :=
  p.records.any StorageProvider.has || p.maySpecializeReads || p.needsLogicalInstances

private def policyReads? (p : Checked) (initial : Option (ReadSelection p)) : Option (ReadSelection p) := do
  let requests ← policyInstances? p (externalBindings p true)
  let earlier ← match initial with
    | some selected => some selected.instances
    | none => (p.methodInstances (visitsOrdinary p)).toOption
  let accepted := Std.HashSet.ofList (earlier.map AdmissionInstances.canonical)
  let extra := requests.filter (!accepted.contains ·)
  guard !extra.isEmpty
  let instances := earlier ++ extra
  match h : AdmissionInstances.prepare p instances (p.procs.map (·.decl)) with
  | .error _ => none
  | .ok (graph,visits,sources) =>
    return ⟨instances,graph,visits,sources,h⟩

def optionalReads? (p : Checked) : Option (ReadSelection p) :=
  let initial := dormantReads? p
  policyReads? p initial <|> initial

def publicationGraph (p : Checked) (prepared : Option Checked := none) : Result Checked := do
  -- The admitted instances carry the scalar read permissions and provider
  -- grants that object-only callers cannot reconstruct from abstract bodies.
  if let some extra := optionalReads? p then return extra.graph
  if let some graph := prepared then return graph
  let ordinary := visitsOrdinary p
  if p.methods.isEmpty && !ordinary then return p
  let instances ← p.methodInstances (visitOrdinary := ordinary)
  let (selected, _, _) ← AdmissionInstances.prepare p instances (p.procs.map (·.decl))
  return selected

/-- The admitted graph keeps original declarations. A native driver
    enters its selected callback even when only the callback is generic. -/
def callbackGraph (p : Checked) : Checked :=
  if !p.procs.any (·.selectedCallback?.isSome) then p else
  {p with procs := p.procs.map fun q =>
    q.selectedCallback?.elim q fun cb => {q with decl.callback := some cb}}

/-- Find inputs forwarded to editable policy positions. -/
private def policyInputs {p : Checked} (reader : ScalarInputs.Reader p) :
    Std.HashSet ScalarInputs.Formal := Id.run do
  let mut seeds := []
  let mut edges := []
  for q in p.procs do
    let d := q.decl
    let choices := reader.context.val.specializations d.name
    let open_ := d.isMethod || d.policyDefault
    let uses := if open_ then {} else CallFrame.uses q.code (fun _ => [])
    if !open_ && choices.isEmpty && uses.isEmpty then continue
    for slot in d.args, i in [:d.args.length] do
      let key := (d.name,i)
      for (_,target) in choices do edges := (key,(target,i)) :: edges
      if d.requiredReadOnly.contains i || d.valueInputs.contains slot.name then continue
      if open_ then seeds := key :: seeds
      else
        for target in uses.getD i [] do edges := (key,target) :: edges
  return Dependents.members edges seeds

/-- A grant holds independently of any future implementation. -/
def unconditionalInput {p : Checked} (reader : ScalarInputs.Reader p) (n : String) (i : Nat) :=
  !(policyInputs reader).contains (n,i)

abbrev DescribeMember := Proc → CheckedProc → Bool → List Requirements.Use → SavedFrame → Member

def describeMember (p : Checked) (dependencies : List Unit) (names : List String)
    (prepared : Option Checked := none) (summaries := true) : Result DescribeMember := do
  let graph ← publicationGraph p prepared
  let byName := graph.proceduresByName
  let inputs := InputPlan.analyze graph
  let known := Std.HashMap.ofList <| (dependencies.flatMap (·.members)).filterMap fun m => m.effects.map (m.signature.name,·)
  let effects := EffectPlan.build graph inputs {lookup := fun n k => (known[n]?).getD (CallSummary.unknown k)}
  let targets := callbackGraph graph
  let flags := environment targets
  let banked := fun n => (flags.getD n 0).testBit 0
  let external := externalBindings targets
  let banks := bankedChoices targets external banked
  let bankWrites ← BankEffects.byteBankWrites graph byName fun n => banked n || banks.contains n
  let grants ← originGrants targets
  let storage ← storageUses p targets
  let policies ← targets.callPolicies []
  let guarded := names.filter fun n => policies.isolation.blocked.contains n && !policies.workers.blocked.contains n
  let effectsByResource := Core.Effects.published ⟨graph,byName,policies.isolation⟩ guarded
  let abis : WorkerABIs graph := {byName, inputs, flags, grants, policies, banked, bankWrites}
  let forwarded := deferredIndex fun _ => policyInputs abis.reader.forwarding
  return fun source q withoutRefusal requirements frame =>
    let n := source.name
    let signature := {Admission.header source with location := source.location}
    let abi := abis.entry n (workerSymbol p.records q ⟨n,[]⟩) effectsByResource[n]?
    let hooks := storage.getD n ([],[])
    let open_ := !q.decl.params.isEmpty && external.contains n
    -- An owner-only exact replacement does not open the interface to
    -- clients, but may leave a native-storing default for other tuples.
    let uncertain := fun (r : CallRestrictions) =>
      open_ || (!q.decl.params.isEmpty && r.nativeTypes.pending.get.contains n)
    let preserves := fun i => !forwarded.get.contains (n,i)
    let abi := {abi with
      readOnly := if open_ then abi.readOnly.filter preserves else abi.readOnly
      ownerReads := if open_ then abi.ownerReads.filter (fun r => preserves r.position) else abi.ownerReads
      mayFault := abi.mayFault || open_, workerSafe := abi.workerSafe && !uncertain policies.workers,
      isolated := abi.isolated && !uncertain policies.isolation,
      resourceFlow := if uncertain policies.isolation then none else abi.resourceFlow}
    { signature, withoutRefusal, body := some (frame.body q), abi, requirements
      calls := calls q ++ hooks.1, storage := hooks.2
      storageTypes? := storageTypes? q.decl
      callTypes? := callTypes? q
      methodSites? := if abi.grants.isEmpty then none else methodSites? q p.methods
      effects := if summaries then some (effects.published n abi.symbol) else none
      retained := abi.retained, mayFault := abi.mayFault, workerSafe := abi.workerSafe }

def admissionProgram (program : Program) (origins : Std.HashMap String String) :=
  if origins.isEmpty then program else
    {program with procs := program.procs.map fun p => {p with linkageOrigin := origins[p.name]?}}

def publishRow (describe : DescribeMember) (hidden : Std.HashSet String)
    (requirements : Requirements.Table) (row : Admission.Row)
    (frame := SavedFrame.capture row.member.checked) : Member :=
  let m := row.member
  let entry := describe m.signature m.checked m.withoutRefusal (requirements.getD m.signature.name []) frame
  if hidden.contains m.signature.name then
    {entry with signature := {entry.signature with isPrivate := true},
                body := entry.body.map fun b => {b with decl := {b.decl with isPrivate := true}}}
  else entry

/-- The archive and the editor memo share the same cleanup rows and occupancy masks. -/
def publicationRows (describe : DescribeMember) (hidden : Std.HashSet String)
    (req : Requirements.Table) (saved : Saved) (rows : List Admission.Row) :=
  (rows.map fun row =>
    let frame := SavedFrame.capture row.member.checked
    (publishRow describe hidden req row frame, cacheEntry saved row frame)).unzip

theorem publicationRows_eq (describe : DescribeMember) (hidden : Std.HashSet String)
    (req : Requirements.Table) (saved : Saved) (rows : List Admission.Row) :
    publicationRows describe hidden req saved rows =
      (rows.map (publishRow describe hidden req), rows.map (cacheEntry saved)) := by
  apply Prod.ext <;> simp [publicationRows, List.map_map, Function.comp_def]

/-- Resolve a static capture before computing the procedure's memo key. Only
    the name and extent affect consumers. The bytes are an independent unit. -/
def bindData (program : Program) : List (String × Nat) → Program
  | [] => program
  | symbols =>
    let sizes := Std.HashMap.ofList symbols
    let bind := fun (s : Slot) => match s.byteLiteral with
      | some lit =>
        match lit.linked with
        | some (name,_) =>
          {s with byteSource := some (.literal {lit with linked := some (name, sizes.getD name 0)})}
        | none => s
      | none => s
    {program with procs := program.procs.map fun p =>
      if p.locals.any (fun s => s.byteLiteral.any (·.linked.isSome)) then
        {p with locals := p.locals.map bind}
      else p}

/-- Source declarations depend only on provider headers. The service can
    request additional checked bodies before it starts admission. -/
def withDeclarations (modules : List Source.Module) (dependencies : List Unit)
    (next : Unit → Frontend.SourceDeclarations → List Source.Module → Result α) : Result α := do
  let dep ← coalesce dependencies
  let (source,headers) ← Frontend.packageDeclarations modules ([dep].flatMap (·.headers))
  next dep source headers

/-- Retain the identity of the private worker in the declaring module.
    Imports already carry the binding checked by their provider. -/
def bindDisposers (p : Program) (imports : List Record) : Program := Id.run do
  unless p.records.any (fun r => (r.disposer.bind StorageProvider.worker?).isSome) do return p
  let imported := Analysis.toMap imports fun r => ((r.origin,r.name),r.disposer)
  let locals := Analysis.toMap p.procs fun d =>
    ((d.origin,d.name), (ProcedureScope.assignName {} .archive d 0).name)
  let records := p.records.map fun r =>
    match r.disposer.bind StorageProvider.worker? with
    | none => r
    | some name =>
      let target := locals.getD (r.origin,name) name
      let mode := if r.disposer.any StorageProvider.clobbersFP then "fp:via:" else "via:"
      {r with disposer := imported.getD (r.origin,r.name) (some (mode ++ target))}
  return {p with records}

/-- The checker and saved rows must see the same resolved storage policies. -/
def preparedSource (p : Program) (dep : Unit) (symbols : List (String × Nat))
    (origins : Std.HashMap String String) :=
  admissionProgram (bindData (bindDisposers p dep.records) symbols) origins

/-- A fixed operand may resolve a call even inside an open template.
    Record the forwarded invocation and its worker selection independently. -/
def closedChoices (p : Checked) (members : List Member) :
    Result (Option (List (ProcInstance × Option ProcInstance)) × Std.HashSet ProcInstance) := do
  let roots := members.flatMap fun m =>
    (m.calls.zip (m.callTypes?.getD [])).filterMap fun (n,ts) =>
      if TypeBindings.narrows ts then some (ProcInstance.mk n ts) else none
  if roots.isEmpty then return (none,{})
  let methods := (p.methods.index roots.length).read
  let byName := p.proceduresByName
  let inspect := fun call => (call,methods.step call ProcedureBindings.receiverTarget?)
  let next := fun (call,choice) => do
    if choice matches MethodChoice.missing then return []
    let target ← MethodChoice.resolve call choice
    if target.types.isEmpty then return []
    if choice matches MethodChoice.forward _ then return [AdmissionInstances.canonical target]
    return ((← byName[target.name]!.calleesAt target.types).filter (!·.types.isEmpty)).map AdmissionInstances.canonical
  let keep := fun ((call,choice) : ProcInstance × MethodChoice) =>
    let d := byName[call.name]!.decl
    if !AdmissionInstances.fixedChoice methods.lookup call (d.isMethod || d.policyDefault) then [] else match choice with
    | MethodChoice.original => [(call,none)]
    | .forward target => [(call,some target)]
    | _ => []
  -- A deeper choice can become fixed or open even behind a worker with
  -- a competing override. Its selectors matter in both directions.
  let calls ← Analysis.Reachable.foldFromRoots roots inspect next (fun xs row => (keep row).reverseAux xs) []
  return (if calls.value.isEmpty then none else some calls.value.reverse, calls.members)

def admitDeclared (issuer : Admission.Issuer) (previous : MemoSnapshot) (origins : Std.HashMap String String)
    (hidden : Std.HashSet String) (dataSymbols : List (String × Nat))
    (dep : Unit) (source : Frontend.SourceDeclarations) (headers : List Source.Module)
    (summaries := true) (retainWorkers := false) : Result Product := do
  let dependencies := [dep]
  let program := preparedSource source.program dep dataSymbols origins
  let deps ← imported dependencies
  let saved := previous.openRows program.records
  let snap ← Core.checkPackage program deps (packageMemo issuer saved)
  let p := snap.checked
  let rows := snap.rows
  let describe ← describeMember p dependencies (rows.map (·.member.signature.name)) snap.selected summaries
  let published := publicationRows describe hidden snap.requirements saved rows
  let members := published.1
  let own := Std.HashSet.ofList (headers.filterMap (·.file))
  let methods := publishMethods p.methods deps.methods
  let residents := p.residentEdits.filter fun (n,_) => (deps.residents.lookup n).isNone
  let ((reads,applications,overrides),choices?) ← (do
    unless methods.isEmpty do checkChoices p.methods (dep.choices?.getD [])
    let (choices,calls) ← closedChoices p members
    let observations ← reads p members calls
    return (observations,choices))
  let image := {headers, slices := snap.slices, members, methods, residents, choices?, records := p.records.filter (own.contains ·.origin)}
  let cache := published.2
  let dependencies := rows.map fun row =>
    (row.member.checked.decl.name, {
      calls := row.inputs.calls.map (·.1.name)
      records := row.inputs.records.map (·.name) : MemberReads})
  return {
    image, cache, dependencies, reads, applications, overrides, recordTerms := saved.catalog rows,
    reviewWorkers := if retainWorkers then p.procs else [],
    checked := (rows.filter (!·.reused)).map (·.member.signature.name),
    reused := (rows.filter (·.reused)).map (·.member.signature.name)}

def admit (issuer : Admission.Issuer) (modules : List Source.Module) (dependencies : List Unit)
    (previous : MemoSnapshot) (origins : Std.HashMap String String := {})
    (hidden : Std.HashSet String := {}) (dataSymbols : List (String × Nat) := []) : Result Product :=
  withDeclarations modules dependencies (admitDeclared issuer previous origins hidden dataSymbols)

/-- A dependency changed optional effects or native ABI facts while the
    admission inputs stayed equal. Recompute summaries over admitted graphs. -/
def refresh (unit : Unit) (dependencies : List Unit) : Result Unit := do
  let p ← link (unit :: dependencies)
  let byName := p.proceduresByName
  let describe ← describeMember p dependencies (unit.members.map (·.signature.name))
  let members := unit.members.map fun m =>
    let q := byName[m.signature.name]!
    describe m.signature q m.withoutRefusal m.requirements (SavedFrame.capture q)
  return {unit with members}

end Vive.Compiler.Package
