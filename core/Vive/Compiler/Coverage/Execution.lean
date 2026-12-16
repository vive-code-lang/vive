-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.ProofReport.Fields
import Vive.Compiler.ProofReport
import Vive.Compiler.Coverage.Locators
import Vive.Compiler.Coverage.Octets
import Vive.Compiler.Coverage.ByteOrigin
import Vive.Compiler.Coverage.ObjectCodec
import Vive.Compiler.Coverage.WorkerService
import Vive.Core.Reference.Interleaving.Partitions
import Vive.Core.Reference.Locality
import Vive.Core.Reference.Interleaving.Projected
import Vive.Core.Reference.Interleaving.Runnable.Execute
import Vive.Core.Reference.Interleaving.Authority.Check
import Vive.Core.Reference.Provider.CallbackAssets
import Vive.Core.Reference.Provider.Shared.Accounting
import Vive.Core.Reference.DequeRead

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode object)

private def referenceFrame (graph : Checked) (root : String) (frame : FrameProof graph root) : Value :=
  match frame with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => proved
    ["Vive.Core.Reference.FrameOccupancy.Composition.history","Vive.Core.Reference.FrameOccupancy.Composition.returned",
     "Vive.Core.Reference.FrameOccupancy.Composition.Outputs.aggregateOrigin",
     "Vive.Core.Reference.FrameOccupancy.Composition.Certificate.owners",
     "Vive.Core.Reference.FrameOccupancy.Composition.Certificate.value",
     "Vive.Core.Reference.FrameOccupancy.Composition.Certificate.separated",
     "Vive.Core.Reference.FrameOccupancy.Composition.Certificate.finalized",
     "Vive.Core.Reference.Ownership.Balance.retired",
     "Vive.Core.Reference.Ownership.Balance.owner_count","Vive.Core.Reference.Ownership.Balance.heap"]
    ["Live slots have their inferred occupancy and nested storage shape at each reached instruction",
     "Either ordinary return meets the declared occupancy and vacates required locals",
     "Each allocated owner is live exactly once or released exactly once. Accounts include saved callers, nested storage and fault unwinding",
     "Retained root references and slices preserve their input value and exact-root reference results project from the named input value"]
    ["Declared input arity, occupancy, descriptors, aggregate loan roots and recursive storage layouts", "Initially funded storage, a valid initial partition of live and released owners, and the Reference execution"]

private def hostedFrame (graph : Checked) (root : String) : FrameProof graph root true → Value
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => conditional
      ["Vive.Core.Reference.FrameOccupancy.Composition.suppliedCurrent",
       "Vive.Core.Reference.FrameOccupancy.Composition.Certificate.prepare",
       "Vive.Core.Reference.FrameOccupancy.Composition.Certificate.dispatch",
       "Vive.Core.Reference.FrameOccupancy.Composition.suppliedReturn","Vive.Core.Reference.Provider.responds"]
      ["Live slots have the inferred occupancy and recursive storage shape, including both worker captures",
       "Ordinary exits satisfy the declared ownership and preserve retained references and exact loan roots"]
      ["Valid initial frame, anchored aggregate loans, typed storage and byte descriptors",
       "Providers supply the declared output shapes and preserve scoped inputs on each exit"]

private def hostedExecution (graph : Checked) (root : String) (frames : TreeProof graph root) (external_ : Bool) : Value :=
  match frames with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok (.unwind _) => (if external_ then conditional else proved)
      ["Vive.Core.Reference.Interleaving.Hosted.Unwind.prefixes","Vive.Core.Reference.Interleaving.Hosted.Unwind.balanced",
       "Vive.Core.Reference.Interleaving.Hosted.Unwind.execute","Vive.Core.Reference.Interleaving.Hosted.Terminal.closed"]
      ["Each successful scheduler step preserves the workers’ ownership until ordinary return or a fault in the entry task",
       "A fault unwinds the stack in order. No worker can take another step after cleanup"]
      ["Valid funded inputs, declared provider transfers and ordinary exits in dispatched workers"]
  | .ok (.ordinary _) =>
    if !external_ then proved
      ["Vive.Core.Reference.Interleaving.Hosted.stock","Vive.Core.Reference.Interleaving.Hosted.execute",
       "Vive.Core.Reference.Interleaving.Hosted.lifetime","Vive.Core.Reference.Interleaving.Hosted.Forest.inventory","Vive.Compiler.Correspondence.Frame.ordered",
       "Vive.Core.Reference.Ownership.Balance.owner_count","Vive.Core.Reference.Ownership.Balance.heap"]
      ["All running, suspended and completed frames together preserve the inventory of owners and storage",
       "A released identity stays released. The actual Reference scheduler meets the declared exit on return"]
      ["Typed, funded inputs and an initially valid partition of live and released owners",
       "Successful scheduler steps. This result does not assert that execution must terminate"]
    else
    let shared := Reference.Provider.Shared.covered graph
    let model := if shared then
      ["Vive.Core.Reference.Provider.Shared.balanced","Vive.Core.Reference.Provider.Shared.scheduled",
       "Vive.Core.Reference.Provider.Shared.Ledger.next_release","Vive.Core.Reference.Provider.Shared.law"]
      else ["Vive.Core.Reference.Interleaving.Hosted.balanced"]
    conditional (model ++ ["Vive.Core.Reference.Interleaving.Hosted.prefixes","Vive.Core.Reference.Interleaving.Hosted.lifetime","Vive.Core.Reference.Interleaving.Hosted.Forest.inventory",
       "Vive.Core.Reference.Interleaving.Hosted.Forest.returned","Vive.Core.Reference.Interleaving.Hosted.Receipt.exchange",
       "Vive.Core.Reference.Interleaving.Hosted.Receipt.confined","Vive.Compiler.Correspondence.Frame.ordered",
       "Vive.Compiler.Correspondence.Frame.Ordered.returned"])
      ["Each finite scheduler prefix preserves the frame facts of running, suspended and returned workers",
       "Every observed handoff obeys the declared buffer transfer and confines writes to granted regions",
       "Current and saved activations preserve the order of each certified source translation",
       "The task tree, host and release history account for every issued owner. A released identity stays released",
       "Nested dispatch, allocation refusal and both call exits preserve the original entry obligations"]
      ["Valid entry storage, distinct issued identities, successful scheduler steps and providers honoring typed transport and access rules",
       if shared then "Initially funded storage and providers obeying the shared-buffer handoff protocol"
       else "Initially funded storage and accounting for resources transferred to or from an external provider",
       "Scheduling fairness, native provider behavior and external I/O remain outside the proof"]

private def byteClaims := [
  "Every originally backed byte region stays valid. Writes are confined to the mutable input ranges, including typed views",
  "Disjoint read-only inputs retain their original bytes"]
private def byteInputs := ["Well-typed inputs with valid backing and exclusive writable ranges"]

private def separation (graph : Checked) (name : String) (names : List String)
    (report : ProofReport.Report) (extra : List String) (origin : String) : Value :=
  match Reference.Interleaving.Hosted.divideFor graph name names with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => report
      [origin,"Vive.Core.Reference.Interleaving.Hosted.Granted.protectsSibling",
       "Vive.Core.Reference.Interleaving.Hosted.Workers.exclusive"]
      ["At most one active worker has permission to write a particular byte of original storage",
       "A sibling cannot change the bytes in another worker's captured view"]
      (byteInputs ++ extra)

private def byteReports (graph : Checked) (name : String) (checks : EntryChecks graph name) :
    List (String × Value) :=
  let select (report : ProofReport.Report) (names : List String) (evidence assumptions claims : List String) (split : Option String) :=
    let checked := Reference.Interleaving.Hosted.accessFor graph name names
    let answer := fun (run : Unit → Value) => match checked with
      | .error e => unsupported graph e.procedure e.pc e.reason
      | .ok _ => run ()
    let bytes := answer fun _ =>
      let (proofs,facts) := if checks.frame.isOk && Reference.Locality.supports graph then
        (["ViveProofs.Concurrency.Locality.replay","ViveProofs.Concurrency.Locality.exchange"],
         ["For fixed input slots and run policy, equal readable bytes preserve serial Reference success or refusal, returned slots and final editable bytes",
          "Two such calls can exchange order with identical replies and final memory when neither can write any byte the other can read"])
        else ([],[])
      report (evidence ++ ["Vive.Core.Reference.Interleaving.Hosted.Protected.readOnly"] ++ proofs)
        (claims ++ byteClaims ++ facts) (byteInputs ++ assumptions)
    let workers := if graph.procs.any Parallel.hasGate then split.toList.map fun origin =>
      ("workerSeparation",answer fun _ => separation graph name names report assumptions origin) else []
    ("byteAuthority",bytes) :: workers
  match checks.tree, checks.arena with
  | some (.ok (.unwind t)), _ =>
    select (if checks.hosted.isSome then conditional else proved) t.frame.names
      ["Vive.Core.Reference.Interleaving.Hosted.Unwind.protectedBytes"]
      ["Declared provider effects and ordinary exits in dispatched workers"]
      ["Terminal fault cleanup preserves original byte regions"]
      (some "Vive.Core.Reference.Interleaving.Hosted.Unwind.separated")
  | some (.ok (.ordinary t)), _ =>
    let external_ := checks.hosted.isSome
    let proof := if external_ then "Vive.Core.Reference.Interleaving.Hosted.protectedBytes" else
      "Vive.Core.Reference.Interleaving.Hosted.stockBytes"
    let splits := if external_ then "Vive.Core.Reference.Interleaving.Hosted.separated" else
      "Vive.Core.Reference.Interleaving.Hosted.stockSeparated"
    select (if external_ then conditional else proved) t.frame.names
      [proof,"Vive.Core.Reference.Interleaving.Hosted.Forest.descriptor","Vive.Core.Reference.Interleaving.Hosted.selectedWriter"]
      (if external_ then ["Provider edits stay within their declared regions"] else [])
      ["Each changed byte has a live writer, even across calls, nested launches and returns"] (some splits)
  | _, some (.ok a) =>
    select a.report a.arena.names ["Vive.Core.Reference.Ownership.Arena.Certificate.protectedBytes"] [] []
      (some "Vive.Core.Reference.Ownership.Arena.Certificate.separated")
  | _, _ =>
    match checks.frame with
    | .ok _ =>
      select proved (graph.procs.map (·.decl.name)) ["Vive.Core.Reference.Interleaving.Hosted.serialBytes"]
        [] ["A serial Reference return or fault preserves memory outside the entry grants"] none
    | .error e =>
      if checks.hosted.any (·.isOk) then
        select conditional (graph.procs.map (·.decl.name)) ["Vive.Core.Reference.Interleaving.Hosted.providerBytes"]
          ["Serial providers preserve their input views, respect their output types and modify bytes only through their writable grants"]
          ["Includes explicit faults and changes to owned callback receivers"] none
      else [("byteAuthority",unsupported graph e.procedure e.pc e.reason)]

private def arenaReport (graph : Checked) (name : String) : Result (ArenaProof graph name) → Value
  | .error why => unsupported graph name none why
  | .ok a =>
    let extra := if a.linear.isOk then
        ["Vive.Core.Reference.Ownership.Arena.Linear.Certificate.parallel",
         "Vive.Core.Reference.Ownership.Arena.Linear.Certificate.returned",
         "Vive.Core.Reference.Ownership.Arena.Linear.Certificate.execute",
         "Vive.Core.Reference.Ownership.Arena.Linear.Certificate.retains","Vive.Core.Reference.Ownership.Arena.Linear.Certificate.delivers",
         "Vive.Core.Reference.Ownership.Arena.Linear.Certificate.serialPrefix",
         "Vive.Core.Reference.Ownership.Arena.Linear.Certificate.provider",
         "Vive.Core.Reference.Ownership.Arena.Linear.Certificate.serial","Vive.Core.Reference.Ownership.Arena.Linear.Reserved.tickets"]
      else if a.scoped.isOk then
        ["Vive.Core.Reference.Ownership.Arena.Scoped.available_iff",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.serialPrefix",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.authorizedProvider",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.returned",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.callable",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Ledger.unpassed",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.samePools",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.lent",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.publishes",
         "Vive.Core.Reference.Ownership.Arena.Scoped.Certificate.collectedInput"]
      else ["Vive.Core.Reference.Ownership.Arena.Access.worker","Vive.Core.Reference.Ownership.Arena.Access.joined"]
    let custody := if a.linear.isOk then
        "Each reservation has exactly one live ticket. Recovery delivers the original payload at its index. Either exit closes the arena"
      else if a.scoped.isOk then
        "Each reservation has exactly one ticket for its pool and index. Unpassed tickets remain with the caller. A published payload stays at its index until the owner recovers it unchanged. Every recovery follows settlement of all tickets for that pool"
      else "The reservation count and target need evidence from the worker or the schedule"
    a.report (["Vive.Core.Reference.Ownership.Arena.Certificate.execute","Vive.Core.Reference.Ownership.Arena.Certificate.parallel",
        "Vive.Core.Reference.Ownership.Arena.Forest.visits"] ++ extra)
      ["At every successful prefix, filled cells match their declared storage layout and their resources belong to the pending store",
       custody] []

private def providerABI (graph : Checked) : Option Value := Id.run do
  let leaves := graph.procs.filter (·.decl.nativeLeaf.isSome)
  if leaves.isEmpty then return none
  let source := graph.declarations
  let mut neutral := true
  for q in leaves do
    match Reference.Provider.certify source graph q with
    | .error why => return some (unsupported graph q.decl.name none why)
    | .ok b => neutral := neutral && b.accounts
  let names := if neutral then
    ["Vive.Core.Reference.Provider.Boundary.balanced","Vive.Core.Reference.Provider.accounted_environment"]
    else []
  let extra := if neutral then
    ["With no external asset transfers, even repeated callbacks preserve the account of live resources"] else []
  return some (conditional
    (names ++ ["Vive.Core.Reference.Provider.Boundary.shape","Vive.Core.Reference.Provider.Boundary.supply",
     "Vive.Core.Reference.Provider.environment","Vive.Core.Reference.Provider.Step.preflight"])
    (extra ++ ["Every reached external or instruction declaration preserves the required input positions and publishes only live outputs",
     "Synchronous callbacks satisfy the caller’s frame obligations through any finite sequence of invocations"])
    ["The host writes valid staged values on the chosen exit, obeys borrowed access and uses the declared callback",
     "Actual host implementations, ambient arithmetic, assembly, calling conventions and storage effects remain trusted"])

private def dequeRead (graph : Checked) (root : String) : Option Value := do
  let cert ← Reference.DequeRead.certify? graph root
  let index := match cert.kind with | .get => "the input index" | .front => "index zero"
  return proved ["Vive.Core.Reference.DequeRead.execute"]
    [s!"Reference selects {index} at (head + index) % capacity",
     "Refusal exactly on out-of-range index or vacant cell, with determined output frame and unchanged memory on either exit"]
    ["DequeRead.Ring inputs, length <= capacity <= 2^63, head < capacity when nonempty",
     s!"At least {cert.kind.steps} Reference steps"]

open Reference.Interleaving in
private def workerGrants (checks : EntryChecks graph root) : Certification.Result (Authority.Plan graph) := do
  if enabled : Typing.protocols graph then
    if let .ok notes := checks.types then return Authority.Plan.ofTyping notes.property enabled
  Authority.certify graph

open Reference.Interleaving in
private def workerProgress (graph : Checked) (root : String) (checks : EntryChecks graph root) (gap : Value) : Value :=
  match workerGrants checks with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok grants =>
    let providers := graph.procs.any (·.decl.nativeLeaf.isSome)
    let localReport := if providers then conditional else proved
    let proof := "Vive.Core.Reference.Interleaving.Runnable."
    let certificate (q : CheckedProc) (names : List String) (resolved : graph.findProc? root = some q)
        (theoremName : String) (report : Report) :=
      match Runnable.certify graph.declarations graph root q names resolved grants with
      | .error e => unsupported graph e.procedure e.pc e.reason
      | .ok _ =>
        let theorems := [proof ++ theoremName, proof ++ "Throughout.run"]
        let claims := ["Every finite sequence of scheduler ticks and conditional launch decisions produces a task, memory and protocol state",
          "A protocol wait or suspended provider is a defined transition and may repeat indefinitely"]
        let inputs := ["Entry values match declared storage layouts, occupancy and loan roots. Protocol grants start in their declared initial state"]
        if providers then report theorems claims (inputs ++
          ["Each attempted provider call with typed inputs either suspends or supplies an outcome satisfying its declared contract"])
        else report (theorems ++ [proof ++ "Progress.execute"]) (claims ++
          ["The executable Reference scheduler returns an outcome or its fuel-exhaustion diagnostic"]) inputs
    match checks.tree, checks.arena with
    | some (.ok w), _ =>
      let c := w.certificate
      certificate c.proc c.frame.names c.resolved w.route localReport
    | _, some (.ok a) => certificate a.arena.root a.arena.names a.arena.resolved
        (if a.linear.isOk then "linear" else if a.scoped.isOk then "scoped" else "destinations") a.report
    | _, _ => gap

private def callerNeeds (c : Reference.Interleaving.Entry.Caller graph root) : List String :=
  let literals := if graph.byteData.isEmpty || !Reference.Interleaving.Entry.anyLiteral graph (fun _ => true) then [] else
    ["Byte literals in the checked bodies have valid backing outside every writable input range"]
  let values := if c.args.any (· matches .opaque | .boxed) then
    "Opaque inputs are live and have no top-level byte descriptor. Each opaque single-field product wraps one value" :: literals
    else literals
  if graph.methods.isEmpty then values else
    "The scheduler uses the named bodies in this declaration graph. Other method bindings require a selected graph" :: values

private def parallelExecution (graph : Checked) (root : String) (scheduled : Bool) (checks : EntryChecks graph root) : Value :=
  let assumptions := ["Typed, backed entry values and exclusive writable ranges", "The modeled scheduler and its primitive contracts"]
  match Reference.Interleaving.Execution.certify graph root with
  | .ok _ => proved
      ["Vive.Core.Reference.Interleaving.Execution.Invariant.step","Vive.Core.Reference.Interleaving.Execution.prefixes",
       "Vive.Core.Reference.Interleaving.Execution.Invariant.inventory","Vive.Core.Reference.Interleaving.Execution.execute"]
      ["Every finite schedule prefix preserves ownership, backing and byte-write confinement without a machine error",
       "Nested or recursive dispatch preserves the split at every live node. Both ordinary exits satisfy the entry obligations"]
      assumptions
  | .error e =>
    match if scheduled then Reference.Interleaving.Projected.certify? graph root else none with
    | some c => proved ["Vive.Core.Reference.Interleaving.Projected.prefixes","Vive.Core.Reference.Interleaving.Projected.execute"]
        ["A windowed entry preserves caller descriptors and confines nested worker writes to authorized byte ranges",
         "Either ordinary return satisfies the entry contract, including preflight and launch refusal"]
        (assumptions ++ callerNeeds c.toCaller)
    | none => workerProgress graph root checks (unsupported graph e.procedure e.pc e.reason)

/-- A worker prefix starts at a dispatch, not at the export's first
    instruction. Include the actual site, even in a specialized helper. -/
private def interleavings (graph : Checked) (root : String) (checks : EntryChecks graph root) : List (String × Value) := Id.run do
  let mut workers : Reference.Interleaving.WorkerCache graph := {}
  let mut sites := #[]
  let mut gap := none
  for q in graph.procs do
    for pc in Parallel.gates q do
      let here := [("procedure",encode q.decl.name),("pc",encode pc),("location",encode q.decl.body[pc]!.location)]
      match workers.gate q pc with
      | .error e =>
        let result := unsupported graph e.procedure e.pc e.reason
        sites := sites.push (object (here ++ [("failure",result)]))
        if gap.isNone then gap := some result
      | .ok c =>
        workers := c.right.remember (c.left.remember workers)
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
    ["Each captured storage owner or loan has one holder across active and saved frames at every worker step",
     "An element borrowed through an input slice or its subrange belongs to the original slice, which still has exactly one holder",
     "At any finite schedule prefix, byte backing stays valid and each step leaves sibling-readable bytes unchanged",
     "Each joined outcome restores declared occupancy and borrowed values. Launch refusal retains the caller and memory",
     "A conditional dispatch resumes the ordinary Reference frame history"]
    ["Caller frame of declared size, typed worker inputs with declared occupancy, no protocol grants at the dispatch",
     "Valid backing and exclusive writes among captures, counting every byte of each typed element. Read-only aliases and disjoint ranges in one region are allowed"])
  let .object fields := result | unreachable!
  let setup := match Reference.Interleaving.Entry.certifyWith workers root with
    | .error e => unsupported graph e.procedure e.pc e.reason
    | .ok c => proved ["Vive.Core.Reference.Interleaving.Entry.reaches"]
        ["The actual entry either refuses before launch or reaches its first dispatch with all worker preconditions",
         "Window preflight preserves the backing and separation of writable captures",
         "Every finite schedule from that dispatch preserves the two worker inventories through the join"]
        (["Well-typed values and declared occupancy at the named entry",
         "Input views are backed over their full byte extents and exclusive when writable"] ++ callerNeeds c.toCaller)
  let scheduled := checks.frame >>= fun _ => Reference.Interleaving.Schedule.check graph
  let result := match scheduled with
    | .error e => unsupported graph e.procedure e.pc e.reason
    | .ok _ => proved
        ["Vive.Core.Reference.Interleaving.Schedule.visited","Vive.Core.Reference.Interleaving.Schedule.returned",
         "Vive.Core.Reference.Interleaving.Schedule.execute"]
        ["The caller and its ordinary helpers match their flow-state occupancy at every active scheduler prefix",
         "On either actual caller return, required locals are vacant and the declared slot occupancy and exact reference origins hold",
         "Each incoming byte or word span and retained root slice preserves its original descriptor",
         "This includes unstarted dispatch and arbitrary nested joins without assuming a serial memory order"]
        ["Declared input arity, occupancy, descriptors, aggregate loan roots and recursive storage layouts",
         "An actual finite Reference schedule and, for the exit facts, an ordinary return"]
  return [("interleaving",object (("sites",encode sites) :: fields)),("dispatchEntry",setup),("scheduledReturn",result),
    ("parallelExecution",parallelExecution graph root scheduled.isOk checks),("workerService",WorkerService.report graph root)]

def executionReports (graph : Checked) (root : String) (checks : EntryChecks graph root) :
    List (String × Value) :=
  let storage := StorageChecks.ofGraph graph
  [("referenceFrame",referenceFrame graph root checks.frame)] ++
    checks.hosted.toList.map (fun r => ("hostedFrame",hostedFrame graph root r)) ++
    checks.tree.toList.map (fun r =>
      (if checks.hosted.isSome then "hostedExecution" else "scheduledOwnership",
        hostedExecution graph root r checks.hosted.isSome)) ++
    checks.arena.toList.map (fun a => ("destinationOwnership",arenaReport graph root a)) ++
    retainedLocators graph root checks ++ octetLoans checks storage ++
    byteOrigins checks storage ++ objectEncoding checks storage ++ byteReports graph root checks ++
    (providerABI graph).toList.map ("providerABI", ·) ++
    (if graph.methods.isEmpty then dequeRead graph root else none).toList.map ("dequeRead", ·) ++ interleavings graph root checks

theorem executionReports_no_sourceProgram (graph : Checked) (name : String)
    (checks : EntryChecks graph name) :
    (executionReports graph name checks).lookup "sourceProgram" = none := by
  unfold executionReports
  repeat' apply missing_append
  all_goals
    first
    | rfl
    | apply missing_map; first | decide | split <;> decide
    | simp only [retainedLocators,octetLoans,byteOrigins,objectEncoding,byteReports,interleavings,Id.run,Bind.bind]
      repeat' first | rfl | split

end Vive.Compiler.Coverage
