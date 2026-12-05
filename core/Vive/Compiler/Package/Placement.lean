-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Workers
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Refinements
import Vive.Core.Native
import Vive.Core.Optimize.ImportBody
import Vive.Compiler.Package.LoopBodies
import Vive.Compiler.Package.Objects

/-! A link first resolves the calling conventions of its rebased
    workers, then assigns them to native object boundaries. -/
namespace Vive.Compiler.Package
open Core Lean

structure Export where
  name : String
  symbol : String
  host : Bool := true
  entryRanges : List WordContract := []
  callSite : Bool := false
  boundCall : Bool := false
  headerInline : Bool := false
  localBodies : Bool := false
  deriving ToJson, FromJson

/-- Placement depends on the concrete graph, including shared helpers and
    symbols referenced by prebuilt objects. A slice keeps those boundaries. -/
structure Selection where
  roots : List String
  boundaries : List String
  selected : List String
  bankRoots : List String
  deriving FromJson

structure Node where
  source : Option String
  generatedTypes : List Ty
  providers : List String
  concrete : Bool
  privateWorker : Bool
  materialized : Bool
  /-- A store change can join or split a host group during incremental planning. -/
  stateTypes : List Ty
  scalarLeaf : Bool
  carriesBanks : Bool
  saves : Bool
  calls : List String
  price : Option Nat
  deriving ToJson

/-- What another object can observe across this boundary. The syntax-level
    refusal fact is also used when rechecking a composed byte access. -/
structure Boundary where
  body : Body
  effects : CallSummary
  flags : Nat
  neverRefuses : Bool
  deriving ToJson

def rootsFor (selection : Option Selection) (exports : List Export) :=
  selection.elim (exports.map (·.name)) (·.roots)

def Selection.mask (selection : Option Selection) := selection.map fun s => Std.HashSet.ofList s.selected

def wanted (mask : Option (Std.HashSet String)) (n : String) := mask.all (·.contains n)

def Workers.exportRoot (workers : Workers) (entry : Export) := workers.root entry.name

/-- A slice can omit hosts and can reach a requested host through a
    different anchor. Only an emitted host needs its binding here. -/
def Workers.missingHost (workers : Workers) (exports : List Export) (mask : Option (Std.HashSet String)) :=
  mask.bind fun chosen => exports.find? fun e =>
    e.host && chosen.contains e.symbol && !workers.index.concrete.contains e.name

def Workers.presentHosts (workers : Workers) (exports : List Export) :=
  exports.filterMap fun e =>
    if e.host then workers.index.concrete[e.name]?.map (fun n => ProcInstance.mk n []) else none

def Workers.checkHosts (workers : Workers) (exports : List Export)
    (mask : Option (Std.HashSet String) := none) : Result _root_.Unit := do
  if let some missing := workers.missingHost exports mask then
    throw s!"selected host '{missing.symbol}' has no source worker '{missing.name}'"
  let g := workers.graph
  -- Specialization already took the union of the roots. Mixed host/archive
  -- requests need only one further traversal, over the host roots together.
  if exports.all (·.host) then Capabilities.checkCallable g
  else if exports.any (·.host) then
    let reachable ← g.instancesFrom (workers.presentHosts exports)
    Capabilities.checkCallable {g with procs := reachable.map fun i => workers.byName[i.name]!}

/-- Only formals can import a stack. Private allocations start empty.
    Explicit saves and linked workers seed the whole connected component. -/
def saves (closed : Bool) (q : CheckedProc) :=
  (match q.decl.nativeLeaf with | some (.linked w) => w.banks | _ => false) ||
  (!closed && q.decl.args.any (·.ty == .owner)) ||
  q.code.any fun ins => match ins with
    | .step op .. => BankEffects.needsBank q.decl.args.length false false op
    | _ => false

/-- A resident operation can delegate to an additional callback. -/
def dependencies (residents : Std.HashMap String ResidentCall) (q : CheckedProc) :=
  calls q ++ (residents[q.decl.name]?).toList.map (·.target)

def plainValue (g : Checked) (ty : Ty) := (ObjectShape.ofType g.records ty).isOk

def scalarLeaf (g : Checked) (deps : CheckedProc → List String) (q : CheckedProc) :=
  (deps q).isEmpty && q.decl.slots.all fun s => plainValue g s.ty

/-- Count a store type once per host, even if several formals use it. -/
def storeTypes (d : Proc) : List Ty :=
  ((Native.HostABI.stateSlots d).map (·.1.ty.referent)).eraseDups

def describe (workers : Workers) (deps : CheckedProc → List String) (flags : Std.HashMap String Nat)
    (closed hostOnly : Bool) (q : CheckedProc) : Node :=
  let n := q.decl.name
  let inst := workers.index.instances[n]?
  let lent := Foreign.lentStores q.decl
  { source := inst.map (·.name), concrete := inst.any (·.types.isEmpty)
    generatedTypes := if inst.isSome then [] else q.decl.args.map (·.ty)
    providers := workers.index.bindings.getD n []
    privateWorker := q.decl.isPrivate, materialized := q.decl.nativeLeaf.isNone || !lent.isEmpty
    stateTypes := storeTypes q.decl ++ lent
    scalarLeaf := scalarLeaf workers.graph deps q, price := importPrice q
    carriesBanks := (flags.getD n 0).testBit 0, saves := hostOnly && saves closed q, calls := deps q }

/-- Local workers introduce no external callers. Archive entries can receive
    saved words from their callers. -/
def hostOnly (closed : Bool) (exports : List Export) (archive : Std.HashSet String) :=
  closed || ((exports.all fun e => e.host || e.localBodies) && archive.isEmpty)

def bankSeeds (nodes : List (String × Node)) (external : Std.HashSet String) :=
  nodes.filterMap fun (n, node) =>
    if node.saves || (node.carriesBanks && external.contains n) then some n else none

def bankEdges (nodes : List (String × Node)) :=
  let carrying := Std.HashSet.ofList (nodes.filterMap fun (n, node) =>
    if node.carriesBanks then some n else none)
  nodes.flatMap fun (n, node) => node.calls.flatMap fun callee =>
    if carrying.contains callee then [(n,callee), (callee,n)] else [(n,callee)]

/-- A saved stack can enter a shared worker through any caller. Follow
    calls both ways, stopping at callees that cannot use or pass on banks.
    Slices reuse this result until calls or either bank fact changes. -/
def bankComponents (nodes : List (String × Node)) (external : Std.HashSet String) : Result (List String) :=
  let seeds := bankSeeds nodes external
  if seeds.isEmpty then pure [] else dependents (bankEdges nodes) seeds

structure Convention where
  flags : Std.HashMap String Nat
  hostOnly : Bool
  bankRoots : List String
  observed : Std.HashSet String

def Convention.fresh (c : Convention) (n : String) := c.hostOnly && !c.observed.contains n

def Convention.banked (c : Convention) (n : String) := !c.fresh n && (c.flags.getD n 0).testBit 0

def Convention.runtime (c : Convention) (n : String) := c.banked n || (c.flags.getD n 0).testBit 3

def Convention.prepare (w : Workers) (flags : Std.HashMap String Nat) (hostOnly : Bool)
    (nodes : List (String × Node)) (objects : Std.HashMap String (List String))
    (selection : Option Selection) : Result Convention := do
  let bankRoots ← match selection with
    | some s => pure s.bankRoots
    | none => if !hostOnly then pure [] else
        bankComponents nodes (nativeReferences w.byName (.ofList w.index.definitions) objects)
  return ⟨flags,hostOnly,bankRoots,Std.HashSet.ofList bankRoots⟩

/-- A sole fresh host may own its worker. Keep shared stores in one host
    group for destructor identity and leave header closures independent. -/
def divideHosts (workers : Workers) (deps : CheckedProc → List String) (c : Convention)
    (exports : List Export) (lent : List Ty) :=
  let state := fun (n : String) => storeTypes workers.byName[n]!.decl
  let states := (exports.filter (·.host)).flatMap fun e => state (workers.exportRoot e)
  let counts := hostCounts (lent ++ states)
  exports.partition fun e =>
    let n := workers.exportRoot e
    e.host && (scalarLeaf workers.graph deps workers.byName[n]! ||
      (!e.headerInline && c.fresh n && (state n).all (counts.getD · 0 == 1)))

def candidates (workers : Workers) (c : Convention) (deps : CheckedProc → List String) (exports : List Export)
    (objects : Std.HashMap String (List String)) (closed : Bool) (selection : Option Selection) : List String :=
  let table := workers.byName
  let root := workers.exportRoot
  match selection with
  | some s => s.boundaries.filter table.contains
  | none =>
    -- A method lending opaque storage uses the same disposer address
    -- as every host that opens that type. Keep its adapter in their unit.
    let lenders := workers.graph.procs.filterMap fun q =>
      let states := Foreign.lentStores q.decl
      if states.isEmpty then none else some (q.decl.name,states)
    let (hosts, others) := divideHosts workers deps c exports (lenders.flatMap Prod.snd)
    lenders.map Prod.fst ++ objectRoots table workers.index.definitions (workers.index.published ++ others.map root)
      (hosts.map root) deps objects closed

def opaqueBody (q : CheckedProc) (w : LinkedWorker) : CheckedProc :=
  let call := NativeLeaf.linked ⟨w, q.decl.linkageOrigin.isNone && q.decl.withoutRefusal q.code⟩
  let decl := {clientSignature (Admission.header q.decl) with nativeLeaf := some call}
  CheckedProc.ofCode decl #[] #[] #[] q.graph.calls

def boundary (q : CheckedProc) (worker : _root_.Unit → LinkedWorker) (flags : Nat) (effects : CallSummary) : Boundary :=
  let wrapper := if q.decl.nativeLeaf.isSome && (Foreign.lentStores q.decl).isEmpty then q
    else opaqueBody q (worker ())
  {body := Body.pack wrapper, effects, flags, neverRefuses := q.decl.withoutRefusal q.code}

structure BoundaryCache where
  read : String → Boundary

/-- Share each inspection across every recipe that references this boundary. -/
def BoundaryCache.build (g : Checked) (read : String → Boundary) : BoundaryCache :=
  let facts := g.procs.foldl (init := ({} : Std.HashMap String (Thunk Boundary))) fun facts q =>
    facts.insert q.decl.name (Thunk.mk fun _ => read q.decl.name)
  ⟨fun n => (facts.getD n (Thunk.mk fun _ => read n)).get⟩

structure Placement where
  localRoots : Std.HashSet String
  localCopies : Thunk (Std.HashSet String)
  boundEntries : Std.HashMap String (List String)
  workers : Workers
  convention : Convention
  dependencies : CheckedProc → List String
  closed : Bool
  mask : Option (Std.HashSet String)
  boundaries : Std.HashSet String
  entries : List String
  nodes : List (String × Node)
  prices : Std.HashMap String (Option Nat)
  facts : BoundaryCache

def Workers.addBoundEntry (w : Workers) (entries : Std.HashMap String (List String)) (e : Export) :=
  if e.host && e.boundCall then
    match w.index.concrete[e.name]? with
    | none => entries
    | some n => entries.insert n (e.symbol :: entries.getD n [])
  else entries

/-- An archive supplies only its declared ABI. Concurrent calls stay
    inside the host's cancellation scope. -/
def Placement.framesFor (l : Placement) (n : String) : List String :=
  let names := l.boundEntries.getD n []
  if names.isEmpty || l.workers.byName[n]!.decl.nativeLeaf.isSome || (l.convention.flags.getD n 0).testBit 2 then []
  else names

/-- An opaque caller keeps its machine code. Rebind the concrete table
    adapters reached through its relocations to this link's storage. -/
private def archiveLenders (program : Checked) (roots : List String)
    (objects : Std.HashMap String (List String)) : Result (List String) := do
  if objects.isEmpty then return []
  let lenders := program.procs.filter fun q => !(Foreign.lentStores q.decl).isEmpty
  if lenders.isEmpty then return []
  let table := program.proceduresByName
  let selected ← program.instancesFrom (roots.map fun n => ⟨n,[]⟩)
  let linked := selected.filterMap fun i => installedSymbol? table[i.name]!
  let required ← Analysis.Reachable.reachableFromRoots linked (fun n => .ok (objects.getD n []))
  let names := Std.HashSet.ofList required
  return lenders.filterMap fun q =>
    let n := q.decl.name
    if names.contains (workerSymbol program.records q ⟨n,[]⟩) then some n else none

def Placement.prepare (program : Checked) (exports : List Export) (trusted : List String)
    (summaries : Std.HashMap String CallSummary) (objects : Std.HashMap String (List String))
    (archive : Std.HashSet String) (closed : Bool) (selection : Option Selection) : Result Placement := do
  let roots := rootsFor selection exports
  let roots := roots ++ (← archiveLenders program roots objects)
  let workers ← Workers.prepare program roots trusted archive
  let mask := Selection.mask selection
  workers.checkHosts exports mask
  let g := workers.graph
  let byName := workers.byName
  let ctx := ScalarInputs.Forwarding.indexed g
  let input := InputPlan.analyze g
  let effects := EffectPlan.build g input {
    lookup := fun n k => (summaries[n]?).getD (CallSummary.unknown k)
    isCallback := (HostView.ABI.direct none).isCallback }
  let faulty := (← g.callRestrictions [] .noFault).blocked
  let env := environment g
  let grants ← originGrants g
  let unsafeWorkers := (← g.callRestrictions [] .concurrent).blocked
  let isolation ← g.callRestrictions [] .isolated
  let standalone := hostOnly closed exports archive
  let residents := Std.HashMap.ofList g.residentEdits
  let deps := Package.dependencies residents
  let nodes := g.procs.map fun q => (q.decl.name,describe workers deps env closed standalone q)
  let convention ← Convention.prepare workers env standalone nodes objects selection
  let bankWrites ← BankEffects.byteBankWrites g byName convention.banked
  let abi := fun n =>
    let flags := env.getD n 0
    let retained := input.getD n []
    (⟨n, retained, scalarPermissions g byName[n]! retained ctx, faulty.contains n,
      convention.banked n, bankWrites.getD n [], flags.testBit 1, flags.testBit 2,
      !unsafeWorkers.contains n, !isolation.blocked.contains n, none, orderedGrants (grants.getD n [])⟩ : LinkedWorker)
  let facts := BoundaryCache.build g fun n =>
    boundary byName[n]! (fun _ => abi n) (env.getD n 0) (effects.published n n)
  let entries := candidates workers convention deps exports objects closed selection
  -- An incremental request can name hosts outside the selected graph.
  let localRoots := exports.filterMap fun e =>
    if e.localBodies then workers.index.concrete[e.name]? else none
  let boundaries := Std.HashSet.ofList entries
  let boundEntries := exports.foldl workers.addBoundEntry {}
  let prices := Std.HashMap.ofList (nodes.map fun (n,node) => (n,node.price))
  -- Gather visits reachable bodies only. Share the eligible set across all
  -- requested roots without scanning the boundaries on the default path.
  let localCopies := Thunk.mk fun _ => boundaries.filter fun n =>
    (prices.getD n none).isSome && !convention.banked n
  return { workers, convention, closed, dependencies := deps, mask, facts, boundaries, prices
           localRoots := Std.HashSet.ofList localRoots, localCopies, boundEntries
           entries := entries.filter (wanted mask), nodes }

end Vive.Compiler.Package
