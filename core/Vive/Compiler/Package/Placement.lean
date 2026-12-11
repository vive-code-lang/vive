-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Workers
import Vive.Core.TableDomain
import Vive.Compiler.Package.Imports
import Vive.Compiler.Package.WordContract
import Vive.Core.Native.TableShape
import Vive.Core.Native.HostABI.Snapshot
import Vive.Core.Native.HostABI.State
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.ImportBody
import Vive.Compiler.Package.LoopBodies
import Vive.Compiler.Package.Objects

/-! A link first resolves the calling conventions of its rebased
    workers, then assigns them to native object boundaries. -/
namespace Vive.Compiler.Package
open Core Lean

deriving instance ToJson, FromJson for Native.TableShape, Native.RowImage

structure Export where
  name : String
  symbol : String
  host : Bool := true
  entryRanges : List WordContract := []
  callSite : Bool := false
  /-- Positions of inputs supplied again at each bound call. -/
  boundCall : Option (List Nat) := none
  headerInline : Bool := false
  localBodies : Bool := false
  /-- The complete package index found no other user of this local worker. -/
  frameOnly : Option Bool := none
  deriving ToJson, FromJson

structure BoundEntry where
  symbol : String
  reborrow : List Nat
  exclusive : Bool
  deriving ToJson, FromJson

def Export.boundEntry? (e : Export) : Option BoundEntry :=
  if e.host then e.boundCall.map (fun indices => ⟨e.symbol, indices, e.frameOnly == some true⟩) else none

/-- Placement depends on the concrete graph, including shared helpers and
    symbols referenced by prebuilt objects. A slice keeps those boundaries. -/
structure Selection where
  roots : List String
  boundaries : List String
  selected : List String
  singleUses : List String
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
  /-- Crossing the header boundary requires replanning even with unchanged callees. -/
  changesStore : Bool
  directEntry : Bool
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
  literal? : Option Native.TableShape := none
  rowImage? : Option Native.RowImage := none
  scalarWorker : Bool := false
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
def withResident (residents : Std.HashMap String ResidentCall) (name : String) (direct : List String) :=
  match residents[name]? with
  | some callback => direct ++ [callback.target]
  | none => direct

def dependencies (residents : Std.HashMap String ResidentCall) (q : CheckedProc) :=
  withResident residents q.decl.name (calls q)

/-- A packed image already has the allocated instructions and callback.
    Link selection needs no SSA or caller signatures. -/
def Body.dependencies (b : Body) (residents : Std.HashMap String ResidentCall) :=
  let direct := (b.decl.bodyFlow b.code).toOption.elim [] fun flow => flow.calls.map Prod.fst
  withResident residents b.decl.name direct

def plainValue (g : Checked) (ty : Ty) := (ObjectShape.validate g.records ty).isOk

structure WorkerFacts (α : Type) where
  read : String → α

/-- Share each inspection across every recipe that references this worker. -/
def WorkerFacts.build (g : Checked) (read : String → α) : WorkerFacts α :=
  let facts := g.procs.foldl (init := ({} : Std.HashMap String (Thunk α))) fun facts q =>
    facts.insert q.decl.name (Thunk.mk fun _ => read q.decl.name)
  ⟨fun n => (facts.getD n (Thunk.mk fun _ => read n)).get⟩

/-- A header can own a plain worker whose only callees are
    small scalar workers. Ordinary adapters can forward a frame. -/
def directEntry (g : Checked) (deps : CheckedProc → List String) (q : CheckedProc)
    (header : Bool := false) (scalar : String → Bool := fun _ => false) : Bool :=
  let localBody := !q.decl.cold && q.decl.nativeLeaf.isNone
  let callees := deps q
  if callees.isEmpty || (header && callees.all scalar) then
    q.decl.slots.all fun s => (localBody && s.ty.isLoan) || plainValue g s.ty
  else !header && localBody && (callees matches [_]) && CallPlacement.forwardsFrame q

/-- A worker boundary applies within a file too. File boundaries alone
    still allow imports between members of that file. -/
def externalWorker (separate : Std.HashSet String) (origin : String) (callee : CheckedProc) :=
  !separate.isEmpty && (separate.contains callee.decl.name ||
    (callee.decl.origin != origin && separate.contains callee.decl.origin))

/-- A scalar adapter to one primitive ambient operation can share its caller's
    unit. Restrict it to one input so commutation cannot change which NaN
    payload a binary primitive propagates. -/
private def Workers.unaryAdapter (w : Workers) (separate : Std.HashSet String) (q : CheckedProc) : Bool := Id.run do
  if q.decl.cold || q.decl.args.countP (·.live) != 1 || !q.decl.slots.all (·.ty.isScalar) then return false
  let some n := CallPlacement.forwardTarget? q | return false
  let some callee := w.byName[n]? | return false
  return !callee.decl.cold && callee.decl.nativeLeaf.any primitiveAmbient &&
    callee.decl.args.countP (·.live) == 1 && !externalWorker separate q.decl.origin callee

/-- The scalar bodies that may accompany a header or loop caller. -/
def Workers.scalarImport (w : Workers) (separate : Std.HashSet String) (n : String) : Bool :=
  let q := w.byName[n]!
  Optimizer.ImportBody.scalarWorker q || w.unaryAdapter separate q

structure HeaderEntries where
  scalar : String → Bool
  direct : Std.HashMap String Bool

/-- Observe the same header decision in full placement and in a slice.
    A forwarding call can fit an ordinary entry even after its callee
    stops qualifying for direct use in a header. -/
def Workers.headerEntries (w : Workers) (deps : CheckedProc → List String) (es : List Export)
    (separate : Std.HashSet String) : HeaderEntries :=
  let names := es.filterMap fun e => if e.headerInline then w.index.concrete[e.name]? else none
  let read := w.scalarImport separate
  if names.isEmpty then ⟨read,{}⟩ else
    let scalar := (WorkerFacts.build w.graph read).read
    let direct := names.map fun n =>
      let q := w.byName[n]!
      let eligible := fun k => scalar k && !externalWorker separate q.decl.origin w.byName[k]!
      (n,directEntry w.graph deps q true eligible)
    ⟨scalar, .ofList direct⟩

/-- Count a store type once per host, even if several formals use it. -/
def storeTypes (d : Proc) : List Ty :=
  ((Native.HostABI.stateSlots d).map (·.1.ty.referent)).eraseDups

/-- At the host boundary an inline record can also carry a disposer. -/
def hostStateTypes (records : List Record) (d : Proc) :=
  storeTypes d ++ Native.HostABI.Snapshot.ownerTypes records d

private def Body.descriptorAccess (b : Body) (headerLocals : Bool) : Bool := Id.run do
  -- Linked workers and open methods transfer descriptors under their
  -- checked exit masks. The package supplies any required disposers.
  if b.decl.nativeLeaf matches some (.linked _) | some (.indirect _) then return true
  let owns := fun (s : Slot) => Foreign.isStore s.ty
  if !b.decl.args.any owns && !b.decl.locals.any owns then return true
  unless b.decl.args.all (fun s => !owns s ||
      (s.live && b.decl.liveOnExit true s && b.decl.liveOnExit false s)) do
    return false
  let arity := b.decl.args.length
  let stores := b.decl.slots.zipIdx.filter fun (s,_) => owns s
  let indices := Std.HashSet.ofList (stores.map Prod.snd)
  return b.code.all fun
    | .step (.drop i) .. => !indices.contains i || (headerLocals && i >= arity)
    | .step op .. =>
      if headerLocals && (ZeroConstruction.emptyStore? op).any (· >= arity) then true else
      if op matches .call .. | .move .. | .pack .. | .unpack .. | .inject .. | .caseOf .. then true else
      -- Returning a mutable loan records an element write. Neither opening
      -- nor returning the loan changes the store descriptor.
      if op.lend?.isSome || op.restore?.isSome then true else
      let loan := op matches .borrow .. | .borrowCell .. | .openSlice ..
      op.foldOperands true (fun ok role i =>
        ok && (!indices.contains i || role == .read || (loan && role == .address))) (fun ok _ => ok)
    | _ => true

/-- Header locals can start empty and use the imported disposer for
    explicit drops or fault cleanup. Keep store helpers in the library. -/
def Body.headerStores (b : Body) := b.descriptorAccess true

/-- Keep a generated indexed edit with its caller when the caller can
    take the store. Its temporary loans and resident layout stay private. -/
def Body.linksStore (b : Body) (selected : Bool) (editors : Std.HashMap String ResidentCall) :=
  !b.descriptorAccess false || b.decl.args.any (fun s => Native.HostABI.isState s.ty) &&
    (selected || (!editors.isEmpty && b.code.any fun
      | .step (.call n ..) .. => editors.contains n
      | _ => false))

/-- Placement needs reachability and single use. Keep the first two sites
    in order so further repetitions in a template do not invalidate the
    entire link. The checked body retains every call. -/
def placementCalls (calls : List String) : List String := collect calls {} []
where
  collect : List String → Std.HashMap String Nat → List String → List String
    | [], _, edges => edges.reverse
    | name :: rest, counts, edges =>
      let count := counts.getD name 0
      if count < 2 then collect rest (counts.insert name (count+1)) (name :: edges)
      else collect rest counts edges

def describe (workers : Workers) (editors : Std.HashMap String ResidentCall) (flags : Std.HashMap String Nat)
    (closed hostOnly : Bool) (q : CheckedProc) (entries : HeaderEntries) (lookup : Bool := false) : Node :=
  let n := q.decl.name
  let inst := workers.index.instances[n]?
  let deps := dependencies editors
  let handles := Foreign.hostOwners workers.graph.records q.decl
  { source := inst.map (·.name), concrete := inst.any (·.types.isEmpty)
    generatedTypes := if inst.isSome then [] else q.decl.args.map (·.ty)
    providers := workers.index.bindings.getD n []
    privateWorker := q.decl.isPrivate, materialized := (suppliedLeaf workers.graph.records q.decl).isNone
    stateTypes := storeTypes q.decl ++ handles
    changesStore := (Body.pack q).linksStore false editors
    directEntry := entries.direct[n]?.getD (directEntry workers.graph deps q), price := importPrice q lookup
    carriesBanks := (flags.getD n 0).testBit 0, saves := hostOnly && saves closed q,
    calls := placementCalls (deps q) }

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
  headers : HeaderEntries

def Convention.fresh (c : Convention) (n : String) := c.hostOnly && !c.observed.contains n

def Convention.banked (c : Convention) (n : String) := !c.fresh n && (c.flags.getD n 0).testBit 0

def Convention.runtime (c : Convention) (n : String) := c.banked n || (c.flags.getD n 0).testBit 3

def Convention.prepare (w : Workers) (flags : Std.HashMap String Nat) (hostOnly : Bool)
    (nodes : List (String × Node)) (objects : Std.HashMap String (List String))
    (selection : Option Selection) (headers : HeaderEntries) : Result Convention := do
  let bankRoots ← match selection with
    | some s => pure s.bankRoots
    | none => if !hostOnly then pure [] else
        bankComponents nodes (nativeReferences w.byName (.ofList w.index.definitions) objects)
  return ⟨flags,hostOnly,bankRoots,Std.HashSet.ofList bankRoots,headers⟩

/-- A sole fresh host may own its worker. Keep shared stores in one host
    group for destructor identity and leave header closures independent. -/
def divideHosts (workers : Workers) (deps : CheckedProc → List String) (c : Convention)
    (exports : List Export) :=
  let state := fun (n : String) => hostStateTypes workers.graph.records workers.byName[n]!.decl
  let states := (exports.filter (·.host)).flatMap fun e => state (workers.exportRoot e)
  let counts := hostCounts (workers.index.handles ++ states)
  exports.partition fun e =>
    let n := workers.exportRoot e
    e.host && ((if e.headerInline then c.headers.direct.getD n false else directEntry workers.graph deps workers.byName[n]!) ||
      (!e.headerInline && c.fresh n && (state n).all (counts.getD · 0 == 1)))

/-- A slice can omit unrelated hosts. Follow all available inline entries
    in one walk, stopping at an explicit or inferred store worker. -/
def Workers.headerWorkers (w : Workers) (editors : Std.HashMap String ResidentCall) (es : List Export) : List String :=
  let names := fun (pick : Export → Bool) =>
    es.filterMap fun e => if pick e then w.index.concrete[e.name]? else none
  let roots := names (·.headerInline)
  if roots.isEmpty then [] else
  let deps := dependencies editors
  let selected := Std.HashSet.ofList (names (·.localBodies))
  let inspect := fun n =>
    let q := w.byName[n]!
    if (Body.pack q).linksStore (selected.contains n) editors then (some n,[]) else (none,deps q)
  let start := roots.flatMap fun n => deps w.byName[n]!
  let found := Analysis.Reachable.foldFromRoots start inspect (fun row => .ok row.2)
    (fun out row => row.1.elim out (· :: out)) []
  found.toOption.map (·.value) |>.getD []

/-- A worker with an export and a caller already has an object. -/
def Workers.unlisted (w : Workers) (es : List Export) (names : List String) :=
  if names.isEmpty then [] else
  let exported := Std.HashSet.ofList (es.map w.exportRoot)
  names.filter (!exported.contains ·)

def candidates (workers : Workers) (c : Convention) (deps : CheckedProc → List String) (exports : List Export)
    (objects : Std.HashMap String (List String)) (closed : Bool) (selection : Option Selection)
    (headers : List String) : List String :=
  let table := workers.byName
  let root := workers.exportRoot
  match selection with
  | some s => s.boundaries.filter table.contains
  | none =>
    let (hosts, others) := divideHosts workers deps c exports
    objectRoots table workers.index.definitions
      (workers.index.published ++ workers.unlisted exports headers ++ others.map root)
      (hosts.map root) deps objects closed

def opaqueBody (q : CheckedProc) (w : LinkedWorker) : CheckedProc :=
  let call := NativeLeaf.linked ⟨w, q.decl.linkageOrigin.isNone && q.decl.withoutRefusal q.code⟩
  let decl := {clientSignature (Admission.header q.decl) with nativeLeaf := some call}
  CheckedProc.ofCode decl #[] #[] #[] q.graph.calls

/-- Only an actual table definition can supply its backing data.
    An archived signature keeps the ordinary call protocol. -/
def literalWorker? (p : CheckedProc) : Option WordTable := do
  guard p.decl.linkageOrigin.isNone
  guard p.decl.nativeLeaf.isNone
  guard (p.code.size == 3 && (p.decl.args matches [_]))
  let .step (.lookup 0 words) 1 2 := p.code[0]! | none
  let .ret true := p.code[1]! | none
  let .ret false := p.code[2]! | none
  return words

/-- A computed C value can be shared across its source copies. -/
private def rowSource? (g : Checked) (find : TableDomain.Lookup g)
    (nested : CheckedProc → Bool) (q : CheckedProc) : Option (String × Native.RowImage) := do
  let spec ← q.decl.tabulate
  guard (q.decl.linkageOrigin.isNone && q.decl.nativeLeaf.isNone)
  guard (!spec.inferred || plainValue g q.decl.args[1]!.ty)
  let ty := q.decl.args[0]!.ty
  let covered := TableDomain.coversStorage ty spec.count ||
    (ty == .word && (TableDomain.outside? find q spec.count spec.width.isSome).isSome)
  let complete := covered && !nested q
  if !spec.inferred then guard complete
  return (q.decl.name,{count := spec.count, complete, width? := spec.width})

def Workers.rowImages (w : Workers) (enabled : Bool) (deps : CheckedProc → List String) :
    Std.HashMap String Native.RowImage :=
  let find : TableDomain.Lookup w.graph := fun n => ⟨w.byName[n]?, (w.byName_eq n).symm⟩
  -- A nested initializer validates even the ordinals its caller never reads.
  -- Compute reachability once, only if a candidate has a callee.
  let tables := Thunk.mk fun _ => Dependencies.flags.analyze w.graph.procs fun q =>
    ⟨q.decl.name,deps q,if q.decl.tabulate.isSome then 1 else 0⟩
  let nested := fun q => (deps q).any fun n => tables.get.getD n 1 != 0
  if enabled then .ofList (w.graph.procs.filterMap (rowSource? w.graph find nested)) else {}

def boundary (records : List Record) (q : CheckedProc) (worker : _root_.Unit → LinkedWorker) (flags : Nat) (effects : CallSummary) (scalar : Bool) (image? : Option Native.RowImage := none) : Boundary :=
  let wrapper := if (suppliedLeaf records q.decl).isSome then q else opaqueBody q (worker ())
  {body := Body.pack wrapper, effects, flags, neverRefuses := q.decl.withoutRefusal q.code,
   literal? := (literalWorker? q).map Native.TableShape.ofTable,
   rowImage? := image?, scalarWorker := scalar}

/-- A recipe selection reuses the full link's order and its membership test. -/
structure SingleUses where
  names : List String
  index : Std.HashSet String := .ofList names

structure Placement where
  localRoots : Std.HashSet String
  headerWorkers : Std.HashSet String
  singleUses : SingleUses
  localCopies : Thunk (Std.HashSet String)
  boundEntries : Std.HashMap String (List BoundEntry)
  workers : Workers
  convention : Convention
  editors : Std.HashMap String ResidentCall
  retained : InputPlan
  closed : Bool
  mask : Option (Std.HashSet String)
  boundaries : Std.HashSet String
  images : Std.HashMap String Native.RowImage
  entries : List String
  nodes : List (String × Node)
  prices : Std.HashMap String (Option Nat)
  importSources : Optimizer.ImportBody.Sources := .build workers.graph workers.byName
  facts : WorkerFacts Boundary
  types : TypeQuery (Native.typeDependencies workers.graph) := .nominals workers.graph.records _

def Placement.dependencies (l : Placement) := Package.dependencies l.editors

def Placement.storeWorker (l : Placement) (n : String) : Bool :=
  (Body.pack l.workers.byName[n]!).linksStore (l.localRoots.contains n) l.editors

def Workers.addBoundEntry (w : Workers) (entries : Std.HashMap String (List BoundEntry)) (e : Export) :=
  match e.boundEntry? with
  | none => entries
  | some frame =>
    match w.index.concrete[e.name]? with
    | none => entries
    | some n => entries.insert n (frame :: entries.getD n [])

/-- An archive supplies only its declared ABI. A source worker can
    provide the execution side of a bound call, including its cancellation scope. -/
def Placement.framesFor (l : Placement) (n : String) : List BoundEntry :=
  let frames := l.boundEntries.getD n []
  if frames.isEmpty || l.workers.byName[n]!.decl.nativeLeaf.isSome then []
  else frames

def Placement.prepare (program : Checked) (exports : List Export) (trusted : List String)
    (summaries : Std.HashMap String CallSummary) (objects : Std.HashMap String (List String))
    (archive : Std.HashSet String) (closed : Bool) (selection : Option Selection)
    (separate : Std.HashSet String) (shareRows : Bool := true) : Result Placement := do
  let workers ← Workers.prepare program (rootsFor selection exports) trusted archive
  let mask := Selection.mask selection
  workers.checkHosts exports mask
  let g := workers.graph
  let byName := workers.byName
  let ctx := ScalarInputs.Forwarding.indexed g (Thunk.pure byName)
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
  let head := workers.headerEntries (Package.dependencies residents) exports separate
  let images := workers.rowImages (standalone && shareRows) (Package.dependencies residents)
  let nodes := g.procs.map fun q => (q.decl.name,describe workers residents env closed standalone q head (images[q.decl.name]?.any (·.complete)))
  let convention ← Convention.prepare workers env standalone nodes objects selection head
  let bankWrites ← BankEffects.byteBankWrites g byName convention.banked
  let abi := fun n =>
    let flags := env.getD n 0
    let retained := input.getD n []
    (⟨n, retained, scalarPermissions g byName[n]! retained ctx, faulty.contains n,
      convention.banked n, bankWrites.getD n [], flags.testBit 1, flags.testBit 4, flags.testBit 2,
      !unsafeWorkers.contains n, !isolation.blocked.contains n, none, orderedGrants (grants.getD n [])⟩ : LinkedWorker)
  let headers := workers.headerWorkers residents exports
  let deps := Package.dependencies residents
  let entries := candidates workers convention deps exports objects closed selection headers
  let facts := WorkerFacts.build g fun n =>
    boundary g.records byName[n]! (fun _ => abi n) (env.getD n 0) (effects.published n n) (head.scalar n) images[n]?
  -- An incremental request can name hosts outside the selected graph.
  let localRoots := exports.filterMap fun e =>
    if e.localBodies then workers.index.concrete[e.name]? else none
  let boundaries := Std.HashSet.ofList entries
  let boundEntries := exports.foldl workers.addBoundEntry {}
  let prices := Std.HashMap.ofList (nodes.map fun (n,node) => (n,node.price))
  -- A sliced plan sees only some callers. Reuse the complete link's
  -- counts until a change to its call graph forces a global replan.
  let single : List String := match selection with
    | some slice => slice.singleUses
    | none => if !convention.hostOnly then [] else
      let counts := hostCounts (exports.map workers.exportRoot ++ nodes.flatMap (·.2.calls))
      entries.filter fun n => counts[n]? == some 1
  -- Compute the eligible set once if any root needs to import bodies.
  let localCopies := Thunk.mk fun _ => boundaries.filter fun n =>
    (prices.getD n none).isSome && !convention.banked n
  return { workers, convention, closed, editors := residents, retained := input, mask, facts, boundaries, images, prices
           localRoots := .ofList localRoots, headerWorkers := .ofList headers, localCopies, singleUses := {names := single}, boundEntries
           entries := entries.filter (wanted mask), nodes }

end Vive.Compiler.Package
