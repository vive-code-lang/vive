-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Compiler.Package.Image
import Vive.Compiler.Package.ABI
import Vive.Compiler.Load
import Vive.Core.Optimize.Inputs

namespace Vive.Compiler.Package
open Core Lean

structure Member where
  signature : Proc
  withoutRefusal : Bool
  body : Option Body
  abi : LinkedWorker
  effects : Option CallSummary
  retained : List Nat
  requirements : List Requirements.Use
  calls : List String
  mayFault : Bool
  workerSafe : Bool
  deriving ToJson, FromJson, Inhabited

/-- The identifier installed by `imported`, using the retained body when present. -/
def Member.workerName (m : Member) : String :=
  m.body.elim m.signature.name (·.decl.name)

structure Unit where
  headers : List Source.Module
  slices : List SliceInterface
  members : List Member
  methods : MethodTable
  residents : List (String × ResidentCall)
  records : List Record
  deriving ToJson, FromJson

def mergeTargets [BEq α] [BEq β] (name : String) (old incoming : List (α × β)) :
    Result (List (α × β)) := do
  let mut targets := old
  for (key, target) in incoming do
    if let some existing := targets.lookup key then
      unless existing == target do throw s!"conflicting providers for '{name}'"
    else targets := (key, target) :: targets
  return targets

/-- Only a binding contributed by this unit is published. Repeated method
    declarations in a diamond keep one row for each selected receiver. -/
def mergeMethods (units : List Unit) : Result MethodTable := do
  let mut result : MethodTable := []
  for u in units do
    for (n, row) in u.methods do
      let old := (result.lookup n).getD {hasDefault := row.hasDefault}
      unless old.hasDefault == row.hasDefault do throw s!"conflicting defaults for '{n}'"
      let targets ← mergeTargets n old.targets row.targets
      let receivers ← mergeTargets n old.receivers row.receivers
      let families ← mergeTargets n old.families row.families
      result := (n,{old with targets, receivers, families}) :: result.filter (·.1 != n)
  return result

/-- Combine two copies of one member from separate dependency paths. -/
def Member.merge (old m : Member) : Result Member := do
  let n := m.signature.name
  unless toJson old.signature == toJson m.signature && toJson (canonicalGrants old.abi) == toJson (canonicalGrants m.abi) &&
      old.withoutRefusal == m.withoutRefusal && old.requirements == m.requirements do
    throw s!"conflicting package procedure '{n}'"
  if let some a := old.body then
    if let some b := m.body then
      unless toJson a == toJson b do throw s!"conflicting checked definitions of '{n}'"
  if let some a := old.effects then
    if let some b := m.effects then unless a == b do throw s!"conflicting effects for '{n}'"
  return {old with body := old.body.orElse (fun _ => m.body), effects := old.effects.orElse (fun _ => m.effects)}

/-- Prebuilt libraries may carry the same dependency. Merge equal declarations
    once and keep an available body. Distinct definitions never share a name. -/
def unionBy [ToJson α] (items : List α) (name : α → String) : Result (List α) := do
  let mut seen : Std.HashMap String α := {}
  let mut out := #[]
  for item in items do
    let n := name item
    if let some prev := seen[n]? then
      unless toJson prev == toJson item do throw s!"conflicting package declaration '{n}'"
    else
      seen := seen.insert n item
      out := out.push item
  return out.toList

/-- Receiver spellings are published by the individual imports. Compare
    their shared declaration with the lexical spelling removed. A derived
    empty constructor adds a procedure to the provider, whose checked
    definition is compared with other copies during member merging. -/
def headerContract (h : Source.Module) : Source.Module :=
  {h with declarations := (h.declarations.filter fun d => d.emptyValue?.isNone || d.procedure.isNone).map fun d =>
    {d with procedure := d.procedure.map fun p => {p with frame.providerMethod? := none}}}

def unionHeaders (headers : List Source.Module) : Result (List Source.Module) :=
  @unionBy Source.Module ⟨fun h => toJson (headerContract h)⟩ headers (fun h => h.file.getD "")

def coalesce (units : List Unit) : Result Unit := do
  let mut members : Std.HashMap String Member := {}
  let mut order := #[]
  for m in units.flatMap (·.members) do
    let n := m.signature.name
    unless m.workerName == n do
      throw s!"package member '{n}' contains a checked body named '{m.workerName}'"
    if let some old := members[n]? then
      members := members.insert n (← old.merge m)
    else
      order := order.push n
      members := members.insert n m
  return {
    headers := ← unionHeaders (units.flatMap (·.headers))
    records := ← unionBy (units.flatMap (·.records)) (·.name)
    slices := ← unionBy (units.flatMap (·.slices)) (·.source.name)
    residents := ← unionBy (units.flatMap (·.residents)) Prod.fst
    methods := ← mergeMethods units
    members := order.toList.map (members[·]!) }

def imported (units : List Unit) : Result Admission.Imports := do
  let entries := units.flatMap (·.members)
  let calls := SSA.signatures (entries.map (·.signature))
  return {
    members := entries.map fun m =>
      let leaf := NativeLeaf.linked ⟨m.abi, m.withoutRefusal⟩
      let q := m.body.elim (CheckedProc.ofCode {m.signature with nativeLeaf := some leaf} #[] #[] #[] calls) (·.open calls)
      ⟨m.signature,q,m.withoutRefusal⟩
    requirements := entries.flatMap fun m =>
      if m.body.isNone then m.requirements.map (Requirements.Fact.mk m.signature.name) else []
    slices := units.flatMap (·.slices)
    methods := ← mergeMethods units
    residents := units.flatMap (·.residents) }

structure SavedFrame where
  unwind : Array (List Nat)
  occupied : FrameMasks
  forgets : List (Nat × Ty)
  deriving ToJson, FromJson, Inhabited

/-- A fresh snapshot can be reused directly in memory or streamed to disk.
    Disk readers compare the same normalized data without decoding old trees. -/
inductive InputKey where
  | fresh (inputs : Admission.Inputs)
  | stored (bytes : String)
  deriving Inhabited

structure Previous extends SavedFrame where
  key : InputKey
  deriving Inhabited

def InputKey.record (r : Record) : Record :=
  {r with fields := r.fields.map fun (f : Field) => {f with location := none}}

/-- Complete normalized declarations belonging to the persisted frames. -/
abbrev RecordTerms := List (String × String)

structure MemoSnapshot where
  rows : List (String × Previous) := []
  records : Option RecordTerms := none

structure Saved where
  frames : Std.HashMap String Previous := {}
  terms : Std.HashMap String (Thunk (String × Bool)) := {}

def MemoSnapshot.openRows (old : MemoSnapshot) (records : List Record) : Saved :=
  let terms := old.records.elim {} fun previous =>
    let prior := Std.HashMap.ofList previous
    Std.HashMap.ofList <| records.map fun r => (r.name, Thunk.mk fun _ =>
      let term := (toJson (InputKey.record r)).compress
      (term, prior[r.name]? == some term))
  ⟨.ofList old.rows, terms⟩

/-- Disk keys reference their package's immutable catalog. In memory, each
    key retains the actual records so entries can also be reused separately. -/
def Saved.matches (saved : Saved) (key : InputKey) (records : List Record) : Bool :=
  match key with
  | .stored _ => records.all fun r => saved.terms[r.name]?.any (·.get.2)
  | .fresh before => decide (before.records.map InputKey.record = records.map InputKey.record)

def Saved.catalog (saved : Saved) (rows : List Admission.Row) : RecordTerms := Id.run do
  if saved.terms.isEmpty then return []
  let mut names : Std.HashSet String := {}
  for row in rows do
    for r in row.inputs.records do names := names.insert r.name
  return names.toList.filterMap fun n => saved.terms[n]?.map fun term => (n, term.get.1)

/-- Callers depend on positional formals. Source origins and local binder spellings
    still belong to the checked definition and its diagnostics. -/
def clientSignature (d : Proc) : Proc := Id.run do
  let some origin := d.linkageOrigin | return d
  if !d.childWindows.isEmpty || (d.nativeLeaf.isSome && !(d.nativeLeaf matches some (.linked _))) then return d
  let names := Std.HashMap.ofList (d.args.zipIdx.map fun (s,i) => (s.name,toString i))
  let rename := fun n => names.getD n n
  let args := d.args.map fun s => {s with
    name := rename s.name, location := none, origins := s.origins.map (·.map rename)
    binding := s.binding.map fun
      | .value n => .value (rename n) | .edit n => .edit (rename n) | .result n => .result (rename n)}
  return {d with
    origin, location := origin, sourceSlots := [], args, yes := d.yes.map rename, no := d.no.map rename
    valueInputs := d.valueInputs.map rename, stagedResults := d.stagedResults.map rename}

/-- Complement of the normalized admission key for a restored source body.
    Frame facts come from the memo. Include locations erased below and the
    final privacy and fault refinements. Refresh can renumber byte literals. -/
def Body.details? (b : Body) : Option Json := do
  let ⟨d,_,_,_,_,excluded⟩ := b
  guard (!d.locals.any (·.byteLiteral.isSome))
  return Json.arr #[toJson d.location, toJson d.sourceSlots, toJson d.isPrivate,
    toJson excluded, toJson (d.tabulate.map (·.location)),
    toJson ((d.args ++ d.locals).map (·.location)), toJson (d.body.map (·.location))]

def InputKey.withoutLocations (d : Proc) : Proc :=
  let fields := fun (ss : List Slot) => ss.map fun s => {s with location := none}
  {d with
    location := "", sourceSlots := [], args := fields d.args, locals := fields d.locals
    body := d.body.map fun (l : Core.Line) => {l with location := ""}
    tabulate := d.tabulate.map fun (t : TableSpec) => {t with location := ""}}

/-- Remove locations and rewrite imported binder names. Whole record
    terms are checked separately and appear by name in the frame key. -/
def InputKey.normalized (k : Admission.Inputs) : Admission.Inputs :=
  let decl := InputKey.withoutLocations
  {k with
    decl := decl k.decl
    calls := k.calls.map fun (d,b) => (decl (clientSignature d),b)
    records := []}

/-- Normalized lines without attributes need only their words. The array and
    attributed object forms are distinct. -/
def InputKey.line : Core.Line → Json
  | {location := "", content} => toJson content.words
  | row => toJson row

def InputKey.slot : Core.Slot → Json
  | {name, ty, live} => Json.arr #[toJson name, toJson ty, toJson live]
  | s => toJson s

def InputKey.procedure (d : Proc) : Json :=
  .arr #[toJson {d with body := #[], args := [], locals := []},
    .arr (d.body.map line), .arr (d.args.toArray.map slot), .arr (d.locals.toArray.map slot)]

/-- Value inputs and staged results identify the body-visible slots
    in the declaration after placement and loan cleanup. -/
def InputKey.logical (k : Admission.Inputs) : Json :=
  let n := InputKey.normalized k
  Json.mkObj [("decl",InputKey.procedure n.decl),
    ("code",toJson n.code), ("calls",toJson n.calls),
    ("records",toJson (k.records.map (·.name))), ("preserved",toJson n.preserved)]

deriving instance DecidableEq for Admission.Inputs

def InputKey.encode : InputKey → String
  | .fresh input => (InputKey.logical input).compress
  | .stored bytes => bytes

/-- Compare typed inputs in memory. Only a disk snapshot needs the encoding.
    The record catalog is checked separately by `Saved.matches`. -/
def InputKey.agrees (old : InputKey) (current : Admission.Inputs) : Bool :=
  match old with
  | .fresh before => decide (InputKey.normalized before = InputKey.normalized current)
  | .stored bytes => bytes == (InputKey.logical current).compress

structure MemberReads where
  calls : List String
  records : List String
  deriving ToJson

structure AdmissionReport where
  image : Unit
  dependencies : List (String × MemberReads)
  checked : List String
  reused : List String
  reads : List String
  applications : List (String × List Ty)
  overrides : List (String × Option Ty)
  deriving ToJson

structure Product extends AdmissionReport where
  cache : List (String × Previous)
  recordTerms : RecordTerms

/-- Include actual selections through a generic, including a private implementation
    whose obligation or effects can change independently of the method header. -/
private def reads (p : Checked) (members : List Member) :
    Result (List String × List (String × List Ty) × List (String × Option Ty)) := do
  let procs := p.proceduresByName
  let direct ← Analysis.Reachable.reachableFromRoots (members.map (·.signature.name))
    fun n => pure (calls procs[n]!)
  let mut names := Std.HashSet.ofList direct
  let mut applications : Std.HashSet (String × List Ty) := {}
  let mut overrides : Std.HashSet (String × Option Ty) := {}
  for n in direct do
    let proc := procs[n]!
    for (target,ts) in ← proc.callSites do
      unless ts.isEmpty do applications := applications.insert (target,ts)
      if proc.decl.params.isEmpty then continue
      let some row := p.methods.lookup target | continue
      -- An open tuple can lose its fixed receiver or default body when
      -- another exact specialization becomes possible.
      if row.hasDefault then overrides := overrides.insert (target, none)
      else if (row.receiverTarget? ts).isSome then
        overrides := overrides.insert (target, ts.head?)
  if p.methods.isEmpty then return (direct, applications.toList, [])
  let roots := members.filterMap fun m =>
    if m.signature.params.isEmpty then some (ProcInstance.mk m.signature.name []) else none
  for inst in ← p.instancesFrom roots do
    names := names.insert inst.name
    for site in ← procs[inst.name]!.calleesAt inst.types do
      names := names.insert site.name
      unless site.types.isEmpty do applications := applications.insert (site.name,site.types)
  return (names.toList, applications.toList, overrides.toList)

def publicationGraph (p : Checked) (prepared : Option Checked := none) : Result Checked := do
  -- Close concrete call paths through generic methods before publishing
  -- grants and worker permissions. An object-only caller cannot recover a
  -- missing provider edge from the optional body or optimization summary.
  -- A generic body may allocate a resident passed only as a type argument.
  let storage := p.records.any StorageProvider.has
  if p.methods.isEmpty && !storage then return p
  if let some graph := prepared then return graph
  let instances ← p.methodInstances (visitOrdinary := storage)
  let (selected, _, _) ← AdmissionInstances.prepare p instances (p.procs.map (·.decl))
  return selected

abbrev DescribeMember := Proc → CheckedProc → Bool → List Requirements.Use → Member

/-- Workers that dispose of stored resources must remain reachable when an
    imported caller's body is omitted. -/
def cleanupCalls (p : Checked) : Result (Std.HashMap String (List String)) := do
  unless p.records.any (fun r => (r.disposer.bind StorageProvider.worker?).isSome) do return {}
  let some select := StorageProvider.required? p.records | throw "missing storage policies"
  let deps ← p.procs.mapM fun q => do
    let storage ← select (q.decl.slots.map (·.ty))
    pure (q.decl.name,(storage.filterMap (·.2.callee?)).eraseDups)
  return Std.HashMap.ofList deps

def describeMember (p : Checked) (dependencies : List Unit) (names : List String)
    (prepared : Option Checked := none) (summaries := true) : Result DescribeMember := do
  let graph ← publicationGraph p prepared
  let byName := graph.proceduresByName
  let ctx := ScalarInputs.Forwarding.indexed graph (Thunk.pure byName)
  let inputs := InputPlan.analyze graph
  let known := Std.HashMap.ofList <| (dependencies.flatMap (·.members)).filterMap fun m => m.effects.map (m.signature.name,·)
  let effects := EffectPlan.build graph inputs {lookup := fun n k => (known[n]?).getD (CallSummary.unknown k)}
  let env := environment graph
  let bankWrites ← BankEffects.byteBankWrites graph byName (fun n => (env.getD n 0).testBit 0)
  let origins ← originGrants graph
  let cleanup ← cleanupCalls p
  let faulty ← graph.callRestrictions [] .noFault
  let unsafeWorkers := (← graph.callRestrictions [] .concurrent).blocked
  let isolation ← graph.callRestrictions [] .isolated
  let guarded := names.filter fun n => isolation.blocked.contains n && !unsafeWorkers.contains n
  let effectsByResource := Core.Effects.published ⟨graph,byName,isolation⟩ guarded
  return fun source q withoutRefusal requirements => Id.run do
    let n := source.name
    let signature := {Admission.header source with location := source.location}
    let bits := env.getD n 0
    let retained := inputs.getD n []
    let abi := ⟨workerSymbol p.records q ⟨n,[]⟩,retained,scalarPermissions graph byName[n]! retained ctx,faulty.blocked.contains n,
      bits.testBit 0,bankWrites.getD n [],bits.testBit 1,bits.testBit 4,bits.testBit 2,
      !unsafeWorkers.contains n,!isolation.blocked.contains n,effectsByResource[n]?,orderedGrants (origins.getD n [])⟩
    return {signature,withoutRefusal,body := some (Body.pack q),abi,
            effects := if summaries then some (effects.published n abi.symbol) else none,
            retained,requirements,calls := calls q ++ cleanup.getD n [],mayFault := abi.mayFault,workerSafe := abi.workerSafe}

def admissionProgram (program : Program) (origins : Std.HashMap String String)
    (edits : Std.HashMap String (List Nat)) :=
  if origins.isEmpty then program else
    {program with procs := program.procs.map fun p =>
      let args := match edits[p.name]? with
        | none => p.args
        | some positions =>
          let slots := positions.foldl (fun (args : Array Slot) i =>
            args.modify i fun s => {s with binding := some (.edit s.name)}) p.args.toArray
          slots.toList
      {p with linkageOrigin := origins[p.name]?, args}}

def packageMemo (identity : String) (saved : Saved)
    (refine : CheckedProc → Std.HashSet String → Result CheckedProc) : Admission.Memo :=
  {package := identity, refine, restore := fun key calls => do
    let old ← saved.frames[key.decl.name]?
    guard (saved.matches old.key key.records && old.key.agrees key)
    return {CheckedProc.ofCode key.decl key.code old.unwind old.occupied calls with implicitForgets := old.forgets}}

def publishRow (describe : DescribeMember) (hidden : Std.HashSet String)
    (requirements : Requirements.Table) (row : Admission.Row) : Member :=
  let m := row.member
  let entry := describe m.signature m.checked m.withoutRefusal (requirements.getD m.signature.name [])
  if hidden.contains m.signature.name then
    {entry with signature := {entry.signature with isPrivate := true},
                body := entry.body.map fun b => {b with decl := {b.decl with isPrivate := true}}}
  else entry

/-- Publish only the keys absent from the package's imported providers. -/
def freshImplementations (old : Option ProcedureBindings) (row : ProcedureBindings) : ProcedureBindings :=
  {row with
    targets := row.targets.filter fun (ts,_) => (old.bind (·.targets.lookup ts)).isNone
    receivers := row.receivers.filter fun (ty,_) => (old.bind (·.receivers.lookup ty)).isNone
    families := row.families.filter fun (n,_) => (old.bind (·.families.lookup n)).isNone}

def publishMethods (methods deps : MethodTable) : MethodTable :=
  methods.filterMap fun (name,row) =>
    let old := deps.lookup name
    let r := freshImplementations old row
    if old.isNone || !r.targets.isEmpty || !r.receivers.isEmpty || !r.families.isEmpty then some (name,r) else none

def cacheEntry (saved : Saved) (row : Admission.Row) : String × Previous :=
  let q := row.member.checked
  let input := row.inputs
  let key := if row.reused then saved.frames[input.decl.name]!.key else
    .fresh input
  (q.decl.name, (⟨⟨q.unwind,q.occupied,q.implicitForgets⟩,key⟩ : Previous))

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
  let imported := Std.HashMap.ofList (imports.map fun r => ((r.origin,r.name),r.disposer))
  let locals := Std.HashMap.ofList (p.procs.map fun d =>
    ((d.origin,d.name), (ProcedureScope.assignName {} true d 0).name))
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
    (origins : Std.HashMap String String) (edits : Std.HashMap String (List Nat)) :=
  admissionProgram (bindData (bindDisposers p dep.records) symbols) origins edits

def admitDeclared (identity : String) (previous : MemoSnapshot) (origins : Std.HashMap String String)
    (hidden : Std.HashSet String) (refine : CheckedProc → Std.HashSet String → Result CheckedProc)
    (edits : Std.HashMap String (List Nat)) (dataSymbols : List (String × Nat))
    (dep : Unit) (source : Frontend.SourceDeclarations) (headers : List Source.Module) (summaries := true) : Result Product := do
  let dependencies := [dep]
  let program := preparedSource source.program dep dataSymbols origins edits
  let deps ← imported dependencies
  let saved := previous.openRows program.records
  let memo := packageMemo identity saved refine
  let snap ← Core.checkPackage program deps memo
  let p := snap.checked
  let rows := snap.rows
  let describe ← describeMember p dependencies (rows.map (·.member.signature.name)) snap.selected summaries
  let members := rows.map (publishRow describe hidden snap.requirements)
  let own := Std.HashSet.ofList (headers.filterMap (·.file))
  let methods := publishMethods p.methods deps.methods
  let residents := p.residentEdits.filter fun (n,_) => (deps.residents.lookup n).isNone
  let image := {headers, slices := snap.slices, members, methods, residents, records := p.records.filter (own.contains ·.origin)}
  let cache := rows.map (cacheEntry saved)
  let dependencies := rows.map fun row =>
    (row.member.checked.decl.name, {
      calls := row.inputs.calls.map (·.1.name)
      records := row.inputs.records.map (·.name) : MemberReads})
  let (reads, applications, overrides) ← reads p members
  return {
    image, cache, dependencies, reads, applications, overrides, recordTerms := saved.catalog rows,
    checked := (rows.filter (!·.reused)).map (·.member.signature.name),
    reused := (rows.filter (·.reused)).map (·.member.signature.name)}

def admit (identity : String) (modules : List Source.Module) (dependencies : List Unit)
    (previous : MemoSnapshot) (origins : Std.HashMap String String := {})
    (hidden : Std.HashSet String := {})
    (refine : CheckedProc → Std.HashSet String → Result CheckedProc := fun p _ => pure p)
    (edits : Std.HashMap String (List Nat) := {}) (dataSymbols : List (String × Nat) := []) : Result Product :=
  withDeclarations modules dependencies (admitDeclared identity previous origins hidden refine edits dataSymbols)

/-- A record can refer to declarations supplied by a different image.
    Check the final catalog with the actual suppliers before installing
    any workers. Older editions may have used different declarations. -/
def linkedImports (units : List Unit) : Result Admission.Imports := do
  let records := units.flatMap (·.records)
  let _ ← Check.checkDeclarations {records,procs := []} (concreteImage := true)
  imported units

theorem linkedImports_ok (ok : linkedImports units = .ok env) : imported units = .ok env := by
  obtain ⟨_,_,done⟩ := Result.bind_ok ok
  exact done

def link (units : List Unit) : Result Checked := do
  let units := [← coalesce units]
  let lib ← linkedImports units
  return ByteLiterals.intern {
    records := units.flatMap (·.records), procs := lib.members.map (·.checked),
    methods := lib.methods, residentEdits := lib.residents}

/-- A dependency changed optional effects or native ABI facts while the
    admission inputs stayed equal. Recompute summaries over admitted graphs. -/
def refresh (unit : Unit) (dependencies : List Unit) : Result Unit := do
  let p ← link (unit :: dependencies)
  let byName := p.proceduresByName
  let describe ← describeMember p dependencies (unit.members.map (·.signature.name))
  let members := unit.members.map fun m => describe m.signature byName[m.signature.name]! m.withoutRefusal m.requirements
  return {unit with members}

end Vive.Compiler.Package
