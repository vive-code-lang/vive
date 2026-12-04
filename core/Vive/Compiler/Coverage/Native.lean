-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Fields
import Vive.Compiler.ProofReport
import Vive.Compiler.Optimization.Lowering
import Vive.Compiler.Optimization.OwnerDefaults.Emission
import Vive.Compiler.Optimization.Compaction.Emission
import Vive.Compiler.Optimization.WordDecisions
import Vive.Compiler.Optimization.Banks
import Vive.Compiler.Optimization.Scheduled
import Vive.Compiler.Coverage.Selected
import Vive.Compiler.Coverage.Rendered
import Vive.Compiler.Coverage.RenderedCallbacks
import Vive.Compiler.Coverage.RenderedObjects
import Vive.Compiler.Coverage.Values
import Vive.Core.Native.Transfers.Check
import Vive.Core.Native.Bounds

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode object)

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

def nativeTrust (graph : Checked) : Result Value := do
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
    ("trusted",encode ["lexical resolution and uncertified lowering","unverified optimizations and C rendering","C compiler and linker",
                       "runtime, host ABI and OS adapters","provider implementations and declared effects"]),
    ("leaves",encode (graph.procs.filterMap nativeLeaf)),("hostTypes",encode hosts),
    ("openDispatch",encode dispatch)]

/-- One default source export. Independent object files carry their own
    input plans and need to be inspected at their own lowering boundary. -/
private def transfers (l : Native.Lowering) (root : String) : Value :=
  match Native.Transfers.inspect l with
  | .error why => unsupported l.graph root none why
  | .ok checked =>
    let external_ := checked.retention.claims.filter fun (n,_) =>
      (l.graph.findProc? n).any (·.decl.nativeLeaf.isSome)
    let body := (if external_.isEmpty then proved else conditional)
      ["Vive.Core.Native.Transfers.preparedInputs","Vive.Core.Native.Transfers.Certificate.selected",
       "Vive.Core.Native.Transfers.Certificate.joined","Vive.Core.Native.Transfers.Call.emitted",
       "Vive.Core.Native.Transfers.Call.prototype","Vive.Core.Native.Transfers.Call.published",
       "Vive.Core.Native.Transfers.Call.entered","Vive.Core.Native.Transfers.Call.refused",
       "Vive.Core.Native.Transfers.Call.popped","Vive.Core.Native.Transfers.Call.external",
       "Vive.Core.Native.Transfers.Live.moved","Vive.Core.Native.Transfers.Live.vacated",
       "Vive.Core.Native.Transfers.Live.dropped","Vive.Core.Native.Transfers.faultLabel","Vive.Core.Native.Transfers.faultOwners"]
      ["The native and Reference call operands agree, including overlapping read-only inputs, window preflight and nested refusal",
       "Selected worker declarations agree with the call plan. Symbolic moves, drops and fault labels account for the remaining live slots"]
      ["Default whole-graph lowering with admitted byte loans and valid window inputs",
       "Distinct writable addresses, recorded frame masks and provider retention of the declared inputs",
       "C data layout, rendering, host bindings, destructor execution and machine code remain trusted"]
    counted body [("retained",encode checked.retention.claims.length),("opaque",encode external_.length)]

private def providerFacts (contract : Native.Bounds.ProviderContract) : Value :=
  let row := fun (facts : ReturnBounds.Row) => facts.map fun f =>
    object [("view",encode f.view),("index",encode f.index),("width",encode f.width)]
  object [("procedure",encode contract.name),("symbol",encode contract.symbol),
    ("retained",encode contract.retained),("ok",encode (row contract.success)),("err",encode (row contract.refusal))]

private def bounds (l : Native.Lowering) (root : String) (report : Native.Bounds.Report) : Value :=
  let extra := report.providers.filter (!·.byValue)
  let facts := [
    "Each omitted check authorized by a worker table fits the live descriptor at the actual access",
    "Specialized bodies require their dispatch gate. A changed address or absent evidence keeps the check"]
  let inputs := ["Default source export, a reached instruction with the recorded descriptor, a valid index value and root arity",
    "For a specialized worker, the matching range or full-store gate holds"]
  let guards := ["Vive.Core.Native.GuardedAccess.selected","Vive.Core.Native.GuardedAccess.authorization",
    "Vive.Core.Native.Bounds.direct_dispatch","Vive.Core.Native.Bounds.full_access",
    "Vive.Core.Native.GuardedAccess.version_bound","Vive.Core.Native.GuardedAccess.stream_bound",
    "Vive.Core.Native.GuardedAccess.selected_step","Vive.Core.Optimizer.Elision.Stream.execution",
    "Vive.Core.Optimizer.Elision.Stream.active","Vive.Core.Optimizer.Elision.Stream.Segment.unrestricted",
    "Vive.Core.Native.GuardedAccess.lap_bound","Vive.Core.Native.GuardedAccess.point_bound",
    "Vive.Core.Native.GuardedAccess.read_bound","Vive.Core.Native.GuardedAccess.shared_bound",
    "Vive.Core.Loops.Affine.Point.packed_bound","Vive.Core.Loops.Ordered.Approved.bulk_bound",
    "Vive.Core.Loops.Ordered.Elements.guard_bound",
    "Vive.Core.Loops.Lanes.Plan.read_bound","Vive.Core.Loops.Lanes.Plan.store_bound",
    "Vive.Core.Loops.Lanes.Plan.window_bound","Vive.Core.Loops.Lanes.Plan.block_bound",
    "Vive.Core.Loops.Lanes.Plan.transfer_bound","Vive.Core.Loops.Lanes.Span.Fit.unsigned",
    "Vive.Core.Native.Emitter.metadata_bound","Vive.Core.Native.Emitter.cell_checked","Vive.Core.Native.Emitter.next_link"]
  let result :=
    if report.sourceTables then proved
      (["Vive.Core.Native.Bounds.inspected_bound","Vive.Core.Native.Bounds.prepared"] ++ guards) facts inputs
    else if report.providerTables then conditional
      (["Vive.Core.Native.Bounds.provider_frame","Vive.Core.Native.Bounds.provider_prefix",
        "Vive.Core.Native.Bounds.abi_supply"] ++ guards)
      facts (inputs ++ ["Providers honor the staged input contract. Additional outcome-specific obligations are listed in providerFacts"])
    else unsupported l.graph root none "call arity or shared input retention is unproved"
  let result := counted result [("ordinary",encode report.ordinary),("guarded",encode report.guarded),
    ("full",encode report.full),("checked",encode report.checked),("byOrigin",encode report.producers)]
  withField result "providerFacts" (encode (extra.map providerFacts))

/-- Specialization and scalar rewrites can change frame histories. Ask
    the scheduler about the exact graph used to prepare these workers. -/
private def scheduledBounds (l : Native.Lowering) (root : String) (report : Native.Bounds.Report) : Option Value := do
  guard (l.graph.procs.any Parallel.hasGate)
  if !report.providerTables then return unsupported l.graph root none "unproved worker input retention"
  if let some q := report.providers.find? (!·.byValue) then
    return unsupported l.graph q.name none "extra provider bounds are outside the modeled schedule"
  if usesArena l.graph then
    match checkArena l.graph root with
    | .error why => return unsupported l.graph root none why
    | .ok a =>
      return a.report ["Vive.Core.Native.Bounds.at_visit","Vive.Core.Reference.Ownership.Arena.Forest.visits",
        "Vive.Core.Reference.Ownership.Arena.Certificate.parallel","Vive.Core.Native.Bounds.noExtraFacts"]
        ["The selected worker table fits the actual index and storage at each reached access"]
        ["Successful steps and the matching specialization gate"]
  match Reference.FrameOccupancy.Composition.certifySupplied (Inspect.declarations l.graph) l.graph root >>= workers with
  | .error e => return unsupported l.graph e.procedure e.pc e.reason
  | .ok proof =>
    let visit := match proof with
      | .ordinary _ => "Vive.Core.Reference.Interleaving.Hosted.Forest.visits"
      | .unwind _ => "Vive.Core.Reference.Interleaving.Hosted.Unwind.visits"
    return (if report.providers.isEmpty then proved else conditional)
      ["Vive.Core.Native.Bounds.at_visit",visit,"Vive.Core.Native.Bounds.noExtraFacts"]
      ["Every worker-table removal at any live activation fits the actual extent, including before either sibling returns"]
      ["Typed inputs, successful scheduler steps, valid index and storage, and the selected specialization gate",
       "Any providers obey their typed transport and byte-access obligations"]

private def byValue (graph : Checked) (result : Value) : Value :=
  let facts := graph.procs.filterMap fun q =>
    let positions := (List.range q.decl.args.length).filter (Foreign.retainedInput q.decl)
    if positions.isEmpty then none else
      some (object [("procedure",encode q.decl.name),("retainedInputs",encode positions)])
  withField result "providerFacts" (encode facts)

private def describeSchedule (p q : Checked) (lemmas : List String) (ticks inputs : String) : Value :=
  let v := proved lemmas
    ["The two executable schedulers agree on the complete returned slots, memory, capabilities, protocols, bank identities, next epochs, saved words and receipts across all completed runs",
     ticks,
     "The selected source uses the scheduler. If the prepared caller selects the serial machine, its returned slots and memory agree with the scheduled result",
     "For entries accepted by both host-callable checks, the actual callable interpreters have the same completed results"]
    [inputs, "Both scheduled executions use identical grants, run options, policy and initial memory"]
  let model := if Optimization.Banks.scheduled q then "scheduler" else "serial"
  let permit := (Capabilities.checkCallable p).isOk && (Capabilities.checkCallable q).isOk
  let v := withField (withField v "semantics" (encode "scheduler")) "preparedSemantics" (encode model)
  withField v "callableComparison" (encode permit)

private def scheduledGraph (p q : Checked) (root : String) (error : Reference.FrameOccupancy.Composition.Failure) : Value :=
  match Optimization.Banks.select p q root with
  | some c =>
    let exact := c.methods.fixed
    let theory := if exact then ["Vive.Compiler.Optimization.Banks.Certificate.clock",
      "Vive.Compiler.Optimization.Banks.Certificate.interleaving"] else []
    let ticks := if exact then "Every finite sequence of scheduler ticks produces the same optional completed result on both graphs, including the default execution budget" else
      "The optional completed result at a prepared budget of n ticks matches that at an original budget in [n,2n]"
    describeSchedule p q
      (["Vive.Compiler.Optimization.Banks.Certificate.run","Vive.Compiler.Optimization.Banks.Certificate.budgets",
       "Vive.Compiler.Optimization.Banks.Selected.chosen","Vive.Compiler.Optimization.Banks.Selected.callable"] ++ theory)
      ticks "Arguments of the declared arity"
  | none =>
    match Optimization.Scheduled.select p q root with
    | some _ =>
      describeSchedule p q
        ["Vive.Compiler.Optimization.Scheduled.Certificate.run","Vive.Compiler.Optimization.Scheduled.Certificate.clock",
         "Vive.Compiler.Optimization.Scheduled.Certificate.callable"]
        "The original and prepared schedulers produce the same optional completed result at every fuel budget"
        "Arguments satisfy the declared entry frame"
    | none => unsupported p error.procedure error.pc error.reason

private def serial := fun (v : Value) => withField v "semantics" (encode "serial")

private def optimizedGraph (p q : Checked) (root : String) (cert : Optimization.Selected.Ordinary p q root) : Value :=
  match cert with
  | .error e => scheduledGraph p q root e
  | .ok ⟨_,.exact _⟩ => serial <| proved ["Vive.Compiler.Optimization.Exact.run"]
      ["Every completed serial execution of the selected graph corresponds in both directions to a run of the graph prepared for native lowering",
       "The return status, returned slots, final memory and provider state agree, including memory after a fault"]
      ["Identical inputs, run policy and provider relation. The comparison uses Reference execution of both graphs and erases fault text"]
  | .ok ⟨mode,.projected _⟩ =>
    let arbitrary := mode matches .unrestricted
    let independent := arbitrary || Optimization.providerFree p
    let retention := !independent && (mode matches .byValue)
    let inputs := if independent then [] else ["Provider replies satisfy their declared output frame"]
    let inputs := if retention then inputs ++ ["The positions listed in providerFacts retain their input value on both returns"] else inputs
    let outcomes := if arbitrary then "Vive.Compiler.Optimization.Certificate.unrestricted" else
      "Vive.Compiler.Optimization.Certificate.outcomes"
    let result := (if independent then proved else conditional) [outcomes,"Vive.Compiler.Optimization.Evidence.run"]
      ["Every completed serial execution of the selected graph corresponds in both directions to a run of the graph prepared for native lowering",
       "The return status, public argument slots, final memory and provider state agree. Fault cleanup releases the same owners in the same order"]
      (["Typed inputs and the same run policy and provider relation. The comparison uses Reference execution of both graphs and erases fault text"]
        ++ inputs)
    serial (if retention then byValue p result else result)

private def comparisons (p q : Checked) (picks : List Optimization.Worker) (root : String)
    (checks : EntryChecks p root) (links : List (String × Value)) (reason : Option String := none) : Value × Value :=
  let frames := Thunk.mk fun _ => checks.hosted.getD (checks.frame.map Reference.Interleaving.Hosted.allowProviders)
  let old := Optimization.inspectGraph p q root frames picks
  let stage := fun value => match reason with
    | none => withField value "stage" (encode "lowering")
    | some why =>
      let report := withField value "stage" (encode "optimizer")
      let report := withField report "stageTheorem" (encode "Vive.Compiler.Optimization.graph_before_layout")
      withField report "loweringError" (encode why)
  (stage (optimizedGraph p q root old),stage (selectedExecution p q root old links picks))

private def beforeLayout (p : Checked) (root : String) (checks : EntryChecks p root) (links : List (String × Value)) (why : String) : Value × Value :=
  match Optimization.beforeLayout p root with
  | .error message =>
    let failure := unsupported p root none message
    (failure,failure)
  | .ok result => comparisons p result.graph (Optimization.selectedChoices result) root checks links (some why)

private def cancellation (graph : Checked) (root : String) (units : Products) : List (String × Value) :=
  if !Native.Mask.required graph then [] else
  let report := match units.external.get with
    | .error why => unsupported graph root none why
    | .ok _ => conditional
      ["ViveProofs.Protocols.Native.selected","ViveProofs.Protocols.Native.emitted_child",
       "ViveProofs.Protocols.Native.masked_prefix","ViveProofs.Protocols.Native.restored_prior",
       "ViveProofs.Protocols.Native.after_publication"]
      ["The default C export includes a protected invocation of the selected worker. Each retained join in an ordinary worker includes a protected child trampoline",
       "Every visited acquisition, worker call, cleanup and publication phase runs with cancellation disabled",
       "Successful restoration reinstates the caller's prior state. A pending request delivered upon restoration follows the completed phases, including the short path on acquisition refusal"]
      ["The C compiler and pthread runtime implement the emitted mask operations",
       "The worker, callbacks and cleanup preserve the mask and use ordinary control transfers"]
  [("nativeCancellation",report)]

private def ownerDefaults (l : Native.Lowering) : Option Value :=
  match Optimization.OwnerDefaults.verify l with
  | .error issue => some (unsupported l.graph issue.proposal.name issue.proposal.pc issue.reason)
  | .ok 0 => none
  | .ok n =>
    let report := proved
      ["Vive.Compiler.Optimization.OwnerDefaults.Producer.result","Vive.Compiler.Optimization.OwnerDefaults.Producer.provider_iff",
       "ViveProofs.Renderer.Owners.statement","ViveProofs.Renderer.Owners.Parsed.writes",
       "ViveProofs.Renderer.Owners.Parsed.acquired","ViveProofs.Renderer.Owners.Prepared.live"]
      ["Applying every selected zero range to otherwise arbitrary fresh words preserves the exact Reference execution at all budgets and the completed executions with foreign replies in both directions",
       "Each ordinary C allocation statement has the reviewed word count, bank preflight, default stores and branch labels. Its stores fit the granted byte extent and initialize exactly the indicated words"]
      ["The allocation decisions and accounting are shared with the Reference policy",
       "The byte model uses 8-bit bytes, live word storage and the specified size_t conversion. The 64-bit acquisition proof uses a header accepted by the owner runtime reader"]
    some (counted report [("allocations",encode n)])

private def compaction (l : Native.Lowering) : Option Value :=
  match Optimization.Compaction.verify l with
  | .error issue => some (unsupported l.graph issue.worker issue.pc "cursor statement does not match its planned transfer")
  | .ok 0 => none
  | .ok n =>
    let report := proved
      ["ViveProofs.Renderer.Compaction.census","ViveProofs.Renderer.Compaction.statement","ViveProofs.Renderer.Compaction.Parsed.step"]
      ["Each ordinary compaction statement parses with the planned slot expressions, element type, transfer and labels in every worker variant",
       "At a reachable instruction the C transfer agrees with the Reference step on refusal, moved elements and live regions. Every success retains the backing identity. An omitted guard holds along the execution history of the selected graph",
       "Element addresses and index updates fit the backing and size_t. Gap and spare cells can contain arbitrary data"]
      ["The root has its declared arity. The native operands represent the live Reference values in valid, disjoint typed homes",
       "The allocation has the stated capacity and positive element size, with a byte extent representable in size_t. The C compiler implements its typed assignment, address projection or memcpy"]
    some (counted report [("instructions",encode n)])

private def tagDecisions (l : Native.Lowering) (root : String) : Option Value := Id.run do
  let n := l.workerFrames.foldl (init := 0) fun n f => f.caseDecisions.foldl (fun k t => k + t.isSome.toNat) n
  if n == 0 then return none
  let g := l.graph
  let source := Inspect.declarations g
  let claims := ["The selected worker gets its tag decisions from the solver on the optimized graph",
    "At each fixed case, a successful Reference step and the ordinary emitter agree on whether to copy the payload or take the refusal edge"]
  let inputs := ["Typed entry arguments in the graph prepared for native lowering"]
  let report := match Reference.FrameOccupancy.Composition.certifySupplied source g root with
    | .ok _ =>
      let local_ := Optimization.providerFree g
      (if local_ then proved else conditional)
        ["Vive.Core.Optimizer.Variants.observed_case","ViveProofs.Renderer.Variants.target"]
        claims (inputs ++ if local_ then [] else ["Provider replies obey their declared output frame"])
    | .error problem =>
      match Reference.Ownership.Arena.certify source g root with
      | .ok _ => conditional
          ["Vive.Core.Reference.Ownership.Arena.Certificate.parallel","ViveProofs.Renderer.Variants.scheduled"]
          claims (inputs ++ ["A live activation of an authorized, funded schedule with valid destination storage and accounted provider replies"])
      | .error _ => unsupported g problem.procedure problem.pc problem.reason
  return some (counted report [("decisions",encode n)])

private def wordDecisions (l : Native.Lowering) (root : String) : Option Value :=
  match Optimization.WordDecisions.certify l root with
  | .error site => some <| unsupported l.graph site.name site.pc "unproved fixed word comparison"
  | .ok (0,_) => none
  | .ok (n,mode) =>
    let retained := mode matches .byValue
    let providers := if retained then ["Provider replies satisfy their declared output frame and preserve the listed inputs"] else []
    let result := (if retained then conditional else proved)
      ["ViveProofs.Renderer.Words.Decisions.step","ViveProofs.Renderer.Words.Decisions.target",
       "ViveProofs.Renderer.Words.Decisions.parses"]
      ["At every fixed word comparison in an ordinary worker, a successful Reference step takes the planned edge, preserving its slots, stack and memory",
       "The ordinary instruction emitter and the C parser select the same label"]
      (["Execution begins at the selected root in the graph prepared for native lowering"] ++ providers)
    let report := counted result [("decisions",encode n)]
    some (if retained then byValue l.graph report else report)

def nativeReports (graph : Checked) (root : String) (concrete : Bool) (checks : EntryChecks graph root)
    (catalog : Correspondence.Catalog) (units := products graph graph root) (named : Correspondence.Selection.Names := [])
    (packet := Correspondence.Lexical.packetCheck catalog graph named root)
    (links : List (String × Value) := []) : List (String × Value) :=
  if !concrete then [] else
    (renderedCallbacks? graph root units).toList.map ("renderedCallbacks", ·) ++
    (renderedObjects? graph root units).toList.map ("renderedObjects", ·) ++
    cancellation graph root units ++ valueReports catalog graph root checks.types units named packet ++ match units.lowering.get with
    | .error why =>
      let gap := unsupported graph root none why
      let pair := beforeLayout graph root checks links why
      [("optimizedGraph",pair.1),("selectedExecution",pair.2),("nativeTransfers",gap),("nativeBounds",gap),("renderedWorker",gap)]
    | .ok l =>
      let report := Native.Bounds.inspect l
      let pair := comparisons graph l.graph (Optimization.choices l) root checks links
      [("optimizedGraph",pair.1),("selectedExecution",pair.2),
        ("nativeTransfers",transfers l root),("nativeBounds",bounds l root report),
        ("renderedWorker",renderedWorker graph l root)] ++
        (ownerDefaults l).toList.map ("nativeOwnerDefaults", ·) ++
        (compaction l).toList.map ("nativeCompaction", ·) ++
        (tagDecisions l root).toList.map ("nativeTagDecisions", ·) ++
        (wordDecisions l root).toList.map ("nativeWordDecisions", ·) ++
        (scheduledBounds l root report).toList.map ("scheduledBounds", ·)

theorem nativeReports_no_sourceProgram (catalog : Correspondence.Catalog) (graph : Checked) (name : String)
    (checks : EntryChecks graph name) (concrete : Bool) (units : Products) (named : Correspondence.Selection.Names)
    (packet := Correspondence.Lexical.packetCheck catalog graph named name)
    (links : List (String × Value) := []) :
    (nativeReports graph name concrete checks catalog units named packet links).lookup "sourceProgram" = none := by
  simp only [nativeReports]
  split
  · rfl
  · repeat' apply missing_append
    all_goals try simp only [valueReports,cancellation,Id.run]
    all_goals repeat' first | rfl | apply missing_map; decide | split | apply missing_append

end Vive.Compiler.Coverage
