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

abbrev DescribeMember := Proc → CheckedProc → Bool → List Requirements.Use → SavedFrame → Member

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
  let inputs := InputPlan.analyze graph
  let known := Std.HashMap.ofList <| (dependencies.flatMap (·.members)).filterMap fun m => m.effects.map (m.signature.name,·)
  let effects := EffectPlan.build graph inputs {lookup := fun n k => (known[n]?).getD (CallSummary.unknown k)}
  let flags := environment graph
  let banked := fun n => (flags.getD n 0).testBit 0
  let bankWrites ← BankEffects.byteBankWrites graph byName banked
  let grants ← originGrants graph
  let cleanup ← cleanupCalls p
  let policies ← graph.callPolicies []
  let guarded := names.filter fun n => policies.isolation.blocked.contains n && !policies.workers.blocked.contains n
  let effectsByResource := Core.Effects.published ⟨graph,byName,policies.isolation⟩ guarded
  let abis : WorkerABIs graph := {byName, inputs, flags, grants, policies, banked, bankWrites}
  return fun source q withoutRefusal requirements frame =>
    let n := source.name
    let signature := {Admission.header source with location := source.location}
    let abi := abis.entry n (workerSymbol p.records q ⟨n,[]⟩) effectsByResource[n]?
    { signature, withoutRefusal, body := some (frame.body q), abi, requirements
      calls := calls q ++ cleanup.getD n []
      effects := if summaries then some (effects.published n abi.symbol) else none
      retained := abi.retained, mayFault := abi.mayFault, workerSafe := abi.workerSafe }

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
  let published := publicationRows describe hidden snap.requirements saved rows
  let members := published.1
  let own := Std.HashSet.ofList (headers.filterMap (·.file))
  let methods := publishMethods p.methods deps.methods
  let residents := p.residentEdits.filter fun (n,_) => (deps.residents.lookup n).isNone
  let image := {headers, slices := snap.slices, members, methods, residents, records := p.records.filter (own.contains ·.origin)}
  let cache := published.2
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
