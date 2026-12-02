-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence
import Vive.Core.Typing
import Vive.Core.Destination.Certificate
import Vive.Compiler.Scheduler
import Vive.Core.KeyLower
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Core.Reference.DequeRead
import Vive.Core.Reference.Interleaving.Entry
import Vive.Core.Reference.Interleaving.Execute

/-! Each theorem is reported only after its certifier accepts this entry. -/
namespace Vive.Compiler.Coverage

open Core
open JsonOutput (Value encode object)

def usage := "vive coverage FILE [PROCEDURE | --typing]"

private def proved (theorems claims assumptions : List String) :=
  object [("status",encode "proved"),("theorems",encode theorems),("claims",encode claims),
          ("assumptions",encode assumptions),("firstUnsupported",.null)]

private def unsupported (graph : Checked) (name : String) (pc : Option Nat) (reason : String) :=
  let d := (graph.findProc? name).map (·.decl)
  let line := pc.bind fun i => d.bind fun p => p.body[i]?
  let failure := object [("procedure",encode name),("sourceName",encode (d.map (·.sourceName))),
    ("location",encode (line.map (·.location) <|> d.map (·.location))),("pc",encode pc),
    ("instruction",encode (line.map (·.words))),("reason",encode reason)]
  object [("status",encode "unsupported"),("theorems",.array []),("claims",.array []),
    ("firstUnsupported",failure)]

/-- The theorem concerns policy closure on a resolved graph. In particular,
    an opaque worker's summary is still a premise of this check. -/
private def callPolicy (graph : Checked) (root : String) (policy : CallPolicy) : Result Value := do
  unless graph.methods.isEmpty && graph.procs.all (fun q => q.decl.params.isEmpty && !q.decl.isMethod) do
    return unsupported graph root none "call policy requires a concrete specialization"
  let r ← graph.callRestrictions [] policy
  if r.blocked.contains root then
    let some (d,_,why) ← r.witness graph policy ⟨root,[]⟩
      | return unsupported graph root none "excluded by the transitive call policy"
    return unsupported graph d.name why.pc why.reason
  let kind := if policy == .isolated then "isolation" else "concurrent-call safety"
  return proved ["Vive.Core.Checked.callPolicy_closed"]
    [s!"Each reached procedure passes the local {kind} rule, and all its callee sites retain that permission"]
    ["Resolved checked graph, compiler-issued local exclusions and reachable call sites",
     "Declared provider effects and independently compiled worker summaries"]

private def typing (graph : Checked) (root : String) : Value :=
  match Typing.certify graph root with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => proved
    ["Vive.Core.Typing.check_iff","Vive.Core.Typing.reachable_typed",
     "Vive.Core.Typing.checked_call","Vive.Core.Typing.checked_return","Vive.Core.Typing.checked_fill",
     "Vive.Core.Check.validType_iff","Vive.Core.CoveredBy.check_iff"]
    ["The terminating checker accepts exactly the explicitly annotated graphs satisfying its rules",
     "Reached instructions, calls and returns have compatible occupancy, loan, grant and structural permission contexts"]
    ["Resolved types, layouts and primitive contracts", "Open generic requirements, imported signatures and provider contracts",
     "Inference supplies candidate annotations. Completeness here concerns checking those annotations"]

/-- Validate every allocated declaration once, including open generics.
    Per-export reports also check the graph after instance selection. -/
def declaredTyping (graph : Checked) : Value :=
  let bodies := graph.procs.filter Typing.body
  let verdict := match bodies.head? with
    | none => object [("status",encode "no bodies")]
    | some first => typing graph first.decl.name
  object [("bodies",encode bodies.length),("typing",verdict)]

private def progress (graph : Checked) (root : String) : Result Value := do
  let isolation ← graph.callRestrictions [] .isolated
  if isolation.callEffect root [] == .safe then return ← callPolicy graph root .isolated
  let analysis := Core.Effects.Context.mk graph graph.proceduresByName isolation
  match Core.Effects.infer analysis ⟨root,[]⟩ with
  | .error reason => return unsupported graph root none reason
  | .ok flow =>
    if let .error reason := Core.Effects.Progress.check flow then return unsupported graph root none reason
    if flow.waits.isEmpty then
      return object [("status",encode "checked"),("theorems",.array []),
        ("claims",encode ["The projected operations have no blocking waits"]),
        ("assumptions",encode ["Declared nonblocking effects and their projection"]),("firstUnsupported",.null)]
    return proved ["Vive.Core.Effects.Progress.progress","Vive.Core.Effects.Progress.lock_order",
        "Vive.Core.Effects.Progress.channel_order"]
      ["Every reachable interaction state is complete or has an enabled transition",
       "Lock dependencies increase in rank. Uninterrupted channel waits decrease in rank"]
      ["The projection and the declared provider and channel contracts",
       "No ambient held locks, valid input handles and private fresh resources",
       "Termination, fairness and progress by external participants are outside this model"]

private def destinationWorker (graph : Checked) (q : CheckedProc) : Option Value := do
  guard <| q.code.any (· matches .step (.destination (.fill ..)) ..)
  for (n,_) in (← q.callSites.toOption) do
    let some issuer := graph.findProc? n | continue
    if (Destination.Worker.certify? q issuer).isSome then
      return proved ["Vive.Core.Destination.Worker.Schedule.finished"]
        [s!"The worker and '{issuer.decl.name}' preserve one ticket per reserved position",
         "After the workers return, finish recovers exactly the filled indices and their payloads"]
        ["One arena, its supplied views and the projected interleaving of its workers",
         "Unpassed calls return ordinarily and preserve arena state"]
  none

private def scheduler (graph : Checked) (root : String) : Value :=
  match Scheduler.assess graph with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok model =>
    let executable := root == "main" && (Model.Scheduler.checkExecutable model).isOk
    proved (["Vive.Language.checked_run"] ++
      if executable then ["Vive.Model.Scheduler.executable_safe"] else [])
      (["Projected scheduler preserves typing and world validity on every finite schedule and meets the declared exit on return"] ++
       if executable then ["Modeled main accounts for heap allocations on unwind and settles granted protocols on return"] else [])
      ["Standard primitive and interference laws", "Represented entry and valid initial world"]

private abbrev FrameProof (graph : Checked) (root : String) :=
  Except Reference.FrameOccupancy.Composition.Failure
    (Reference.FrameOccupancy.Composition.Certificate (Inspect.declarations graph) graph root)

private def referenceFrame (graph : Checked) (root : String) (frame : FrameProof graph root) : Value :=
  match frame with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => proved
    ["Vive.Core.Reference.FrameOccupancy.Composition.history", "Vive.Core.Reference.FrameOccupancy.Composition.returned"]
    ["Definite Reference frame occupancy at visited instructions",
     "Either ordinary return meets the declared occupancy and vacates required locals",
     "Retained root references and slices preserve their input value and exact-root reference results project from the named input value"]
    ["Declared input arity, occupancy, byte descriptors and product field counts", "Reference history or ordinary machine return"]

private def dequeRead (graph : Checked) (root : String) : Option Value := do
  let cert ← Reference.DequeRead.certify? graph root
  let index := match cert.kind with | .get => "the input index" | .front => "index zero"
  return proved ["Vive.Core.Reference.DequeRead.execute"]
    [s!"Reference selects {index} at (head + index) % capacity",
     "Refusal exactly on out-of-range index or vacant cell, with determined output frame and unchanged memory on either exit"]
    ["DequeRead.Ring inputs, length <= capacity <= 2^63, head < capacity when nonempty",
     s!"At least {cert.kind.steps} Reference steps"]

private def nativeLeaf (q : CheckedProc) : Option Value := do
  let leaf ← q.decl.nativeLeaf
  let (kind,symbol) := match leaf with
    | .external s => ("external",some s) | .indirect s => ("indirect",some s)
    | .linked w => ("linked",some w.symbol) | .assembly _ => ("assembly",none)
    | .ambient _ => ("ambient",none)
  let obligations := match leaf with
    | .linked w => [("grants",encode w.grants)]
    | .external _ | .indirect _ =>
      [("threadSafe",encode q.decl.threadSafeForeign),("noescape",encode q.decl.foreignMode.borrowsBytes)]
    | _ => []
  return object <| [("procedure",encode q.decl.name),("sourceName",encode q.decl.sourceName),
    ("location",encode q.decl.location),("kind",encode kind),("symbol",encode symbol),
    ("callback",encode (q.decl.callback.map Prod.fst))] ++ obligations

/-- A worker prefix starts at a dispatch, not at the export's first
    instruction. Include the actual site, even in a specialized helper. -/
private def interleavings (graph : Checked) (root : String) (frame : FrameProof graph root) : List (String × Value) := Id.run do
  let mut sites := #[]
  let mut gap := none
  for q in graph.procs do
    for pc in Parallel.gates q do
      let here := [("procedure",encode q.decl.name),("pc",encode pc),("location",encode q.decl.body[pc]!.location)]
      match Reference.Interleaving.certify graph q pc with
      | .error e =>
        let result := unsupported graph e.procedure e.pc e.reason
        sites := sites.push (object (here ++ [("failure",result)]))
        if gap.isNone then gap := some result
      | .ok c =>
        let s := c.site
        sites := sites.push (object (here ++ [("left",encode s.left.name),("right",encode s.right.name),
          ("both",encode s.both),("leftOnly",encode s.leftOnly),("rightOnly",encode s.rightOnly),
          ("neither",encode s.neither),("unstarted",encode s.unstarted)]))
  if sites.isEmpty then return []
  let result := gap.getD (proved
    ["Vive.Core.Reference.Interleaving.Inputs.ofCaller", "Vive.Core.Reference.Interleaving.prefixes",
     "Vive.Core.Reference.Interleaving.Inventory.protected", "Vive.Core.Reference.Interleaving.Realizes.resident",
     "Vive.Core.Reference.Interleaving.Status.returns",
     "Vive.Core.Reference.Interleaving.resume"]
    ["Each captured owner or loan has one holder across active and saved frames at every worker step",
     "Each reference derived from a slice points to a resident of its still-held input",
     "At any finite schedule prefix, byte backing stays valid and each step leaves sibling-readable bytes unchanged",
     "Each joined outcome restores declared occupancy and borrowed values. Launch refusal retains the caller and memory",
     "A conditional dispatch resumes the ordinary Reference frame history"]
    ["Caller frame of declared size, typed worker inputs with declared occupancy, no protocol grants at the dispatch",
     "Valid backing and exclusive caller byte writes. Read-only aliases and disjoint ranges in one region are allowed"])
  let .object fields := result | unreachable!
  let setup := match Reference.Interleaving.Entry.certify graph root with
    | .error e => unsupported graph e.procedure e.pc e.reason
    | .ok _ => proved ["Vive.Core.Reference.Interleaving.Entry.reaches"]
        ["The actual entry either refuses before launch or reaches its first dispatch with all worker preconditions",
         "Window preflight preserves the backing and separation of writable captures",
         "Every finite schedule from that dispatch preserves the two worker inventories through the join"]
        ["Well-typed values and declared occupancy at the named entry",
         "Input byte descriptors are backed and exclusive when writable"]
  let result := match frame >>= fun _ => Reference.Interleaving.Schedule.check graph with
    | .error e => unsupported graph e.procedure e.pc e.reason
    | .ok _ => proved
        ["Vive.Core.Reference.Interleaving.Schedule.visited","Vive.Core.Reference.Interleaving.Schedule.returned",
         "Vive.Core.Reference.Interleaving.Schedule.execute"]
        ["The caller and its ordinary helpers match their flow-state occupancy at every active scheduler prefix",
         "On either actual caller return, required locals are vacant and the declared slot occupancy and exact reference origins hold",
         "Each incoming byte or word span and retained root slice preserves its original descriptor",
         "This includes unstarted dispatch and arbitrary nested joins without assuming a serial memory order"]
        ["Declared input arity, occupancy, byte descriptors and product field counts",
         "An actual finite Reference schedule and, for the exit facts, an ordinary return"]
  return [("interleaving",object (("sites",encode sites) :: fields)),("dispatchEntry",setup),("scheduledReturn",result)]

private def nativeTrust (graph : Checked) : Result Value := do
  let records := Std.HashMap.ofList (graph.records.map fun r => (r.name,r))
  let types ← Ty.storedTypes records (graph.procs.flatMap fun q => q.decl.slots.map (·.ty))
  let hosts := types.filterMap fun ty => match ty with
    | .host _ => some (object [("type",encode ty.spelling)])
    | .named name _ => do
      let r ← records[name]?
      guard (r.isHostOwned || r.isHostView || r.allocator.isSome || !r.vtable.isEmpty)
      return object [("type",encode ty.spelling),("allocator",encode r.allocator),
        ("destructor",encode (r.hostBinding.map (·.dropSymbol))),("methods",encode (r.vtable.map Prod.fst))]
    | _ => none
  let dispatch := graph.procs.filterMap fun q =>
    if q.decl.isMethod || (graph.methods.lookup q.decl.name).isSome then some q.decl.name else none
  return object [("proved",encode false),
    ("trusted",encode ["source lowering","optimizer and C rendering","C compiler and linker",
                       "runtime, host ABI and OS adapters","provider implementations and declared effects"]),
    ("leaves",encode (graph.procs.filterMap nativeLeaf)),("hostTypes",encode hosts),
    ("openDispatch",encode dispatch)]

/-- Abstract declarations have no selected concrete instance. Visit direct
    checked bodies, retaining the method table so open dispatch stays visible. -/
private def direct (graph : Checked) (name : String) : Result Checked := do
  let names ← Analysis.Reachable.reachableFromRoots [name] fun n => do
    let q ← graph.procedure n
    return (← q.callSites).map Prod.fst
  return {graph with procs := ← names.mapM graph.procedure}

inductive Evidence where
  | standalone (files : Option Source.Files)
  | package (units : List Package.Unit) (sources : List Package.Admitted)

def report (p : Checked) (name? : Option String) (origin? : Option String := none)
    (evidence : Evidence := .standalone none) : Result Value := do
  let roots ← match name? with
    | some name => pure [← p.procedure name]
    | none => pure (p.procs.filter fun q => !q.decl.isPrivate && origin?.all (· == q.decl.origin))
  let correspondence := match evidence with
    | .standalone files => Correspondence.report files p
    | .package units sources => Correspondence.reportPackage units sources p
  let prepare := p.prepareRoots
  let exports ← roots.mapM fun q => do
    let d := q.decl
    let concrete := d.params.isEmpty && !d.isMethod
    let (graph,named) ← if concrete then prepare d.name else do pure (← direct p d.name, [])
    let names := Std.HashMap.ofList (named.map fun (i,n) => (n,i.spelling))
    let methods := graph.procs.find? fun r => (graph.methods.lookup r.decl.name).isSome
    let schedule := match methods with
      | some r => unsupported graph r.decl.name none "dispatch requires a concrete instance"
      | none => scheduler graph d.name
    let checked := if d.nativeLeaf.isSome || d.isMethod then ["declaration and signature"]
      else ["slot types and occupancy", "loans and access", "exit and disposal obligations",
            "call effects and type requirements", "protocol grants"]
    let bodies := graph.procs.map fun worker =>
      object [("procedure",encode worker.decl.name),("location",encode worker.decl.location),
              ("instance",encode (names.getD worker.decl.name worker.decl.name))]
    let exact := if methods.isNone then dequeRead graph d.name else none
    let frame := Reference.FrameOccupancy.Composition.certify (Inspect.declarations graph) graph d.name
    let progress? ← if !d.deadlockFree then pure none
      else if concrete then some <$> progress graph d.name
      else pure (some (unsupported graph d.name none "select the concrete worker to check its waits"))
    let proofs := [("typing",typing graph d.name),("scheduler",schedule),("referenceFrame",referenceFrame graph d.name frame),
      ("workerSafety",← callPolicy graph d.name .concurrent), ("isolation",← callPolicy graph d.name .isolated)] ++
      exact.toList.map ("dequeRead", ·) ++ interleavings graph d.name frame ++ correspondence graph named d.name ++
      progress?.toList.map ("progress", ·) ++ (destinationWorker graph (← graph.procedure d.name)).toList.map ("destinationWorker", ·)
    return object [("procedure",encode d.name),("sourceName",encode d.sourceName),("location",encode d.location),
      ("graph",encode (if concrete then "concrete" else "declaration")),("bodies",encode bodies),
      ("checked",encode checked),("proofs",object proofs),
      ("nativeTrust",← nativeTrust graph)]
  return object [("exports",encode exports)]

end Vive.Compiler.Coverage
