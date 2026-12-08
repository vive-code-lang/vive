-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Host
import Vive.Compiler.Coverage.Releases
import Vive.Compiler.Correspondence
import Vive.Core.Typing
import Vive.Core.Destination.Certificate
import Vive.Compiler.Scheduler
import Vive.Core.KeyLower
import Vive.Core.Effects.Control
import Vive.Compiler.Coverage.Execution
import Vive.Compiler.Coverage.Native
import Vive.Compiler.Coverage.Service
import Vive.Compiler.Coverage.GrantedViews
import Vive.Compiler.Coverage.Views
import Vive.Compiler.Coverage.Libraries
import Vive.Compiler.Coverage.Protocols
import Vive.Compiler.Coverage.CallPolicy

/-! Each theorem is reported only after its certifier accepts this entry. -/
namespace Vive.Compiler.Coverage

open Core
open JsonOutput (Value encode object)

def usage := "vive coverage FILE [PROCEDURE [--waits | --without PASS ...] | --typing | --entries] [--core-library PROVIDER] [--host-types METADATA]"

open ProofReport

def typingReport (graph : Checked) (root : String) (proof : TypeProof graph root) : Value :=
  match proof with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => proved
    ["Vive.Core.Typing.check_iff","Vive.Core.Typing.certify_iff",
     "Vive.Core.Typing.reconstruct_iff","Vive.Core.Typing.selected_exit","Vive.Core.Typing.certified_masks","Vive.Core.Typing.Masks.admitted_order",
     "Vive.Core.Typing.Reconstruction.agrees_iff","Vive.Core.CallFrame.checks_iff","Vive.Core.CallFrame.discovered","Vive.Core.CallFrame.infer_iff",
     "Vive.Core.Typing.certified_sites","Vive.Core.Typing.certified_minimal","Vive.Core.Typing.certified_grants",
     "Vive.Core.Typing.Flow.solution_iff","Vive.Core.Typing.certified_procedure",
     "Vive.Core.Typing.Authority.infer_iff","Vive.Core.Typing.contracts_terminate",
     "Vive.Core.Typing.Nominals.admits_iff","Vive.Core.Typing.reachable_typed",
     "Vive.Core.Typing.checked_call","Vive.Core.Typing.checked_return","Vive.Core.Typing.checked_fill",
     "Vive.Core.Check.validType_iff","Vive.Core.CoveredBy.check_iff"]
    ["The terminating checker accepts exactly the explicitly annotated graphs satisfying its rules",
     "Call preservation is greatest on the demanded inputs and exits that have inspectable bodies",
     "For the selected preservation plan, certification succeeds exactly when the implicit typing rules have a solution",
     "Reconstruction decides existence even without occupancy and cleanup annotations. The supplied masks agree with the inferred contexts",
     "The inferred flow table of each body is least among all well-scoped solutions, including every explicitly typed assignment",
     "Reached instructions, calls and returns have compatible occupancy, loan, grant and structural permission contexts"]
    ["Resolved types, layouts and primitive contracts", "Open generic requirements, imported signatures and provider contracts",
     "Implicit contexts follow from the entries. Explicit checking can accept weaker annotations that agree with different occupancy masks"]

/-- Validate every allocated declaration once, including open generics.
    Per-export reports also check the graph after instance selection. -/
def declaredTyping (graph : Checked) : Value :=
  let bodies := graph.procs.filter Typing.body
  let verdict := match bodies.head? with
    | none => object [("status",encode "no bodies")]
    | some first => typingReport graph first.decl.name (Typing.certify graph first.decl.name)
  object [("bodies",encode bodies.length),("typing",verdict)]

private def projectedProgress (graph : Checked) (root : String) : Result Value := do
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
       "Lock dependencies increase in rank. Consecutive interaction steps while a channel is blocked decrease in rank"]
      ["The projection and the declared provider and channel contracts",
       "No ambient held locks, valid input handles and private fresh resources",
       "Termination, fairness and progress by external participants are outside this model"]

/-- Replay the checked instructions independently of the admission analysis.
    Imported wait summaries may suffice for admission without proving a body. -/
def interaction (graph : Checked) (root : String) : Value :=
  match Core.Effects.Control.certify graph root with
  | .error reason => unsupported graph root none reason
  | .ok _ => proved
      ["Vive.Core.Effects.Control.Execution.start","Vive.Core.Effects.Control.Execution.checkedStep",
       "Vive.Core.Effects.Control.Execution.enter","Vive.Core.Effects.Control.Execution.denied",
       "Vive.Core.Effects.Control.Execution.bank",
       "Vive.Core.Effects.Control.Execution.dispatch","Vive.Core.Effects.Control.Execution.join",
       "Vive.Core.Effects.Control.Execution.callback","Vive.Core.Effects.Control.Execution.reply",
       "Vive.Core.Effects.Control.Execution.exit","Vive.Core.Effects.Control.identifies",
       "Vive.Core.Effects.Control.Execution.no_deadlock","Vive.Core.Effects.Progress.lock_order_steps",
       "Vive.Core.Effects.Progress.channel_order"]
      ["No unfinished interleaving can consist entirely of disabled provider waits and pending joins",
       "Handle identities and wait modes agree with the actual inputs. Every lock dependency increases in rank",
       "Consecutive interaction states with a blocked channel decrease in rank. Local steps may stutter"]
      ["Resolved procedures and typed inputs, including field counts at unpack",
       "Distinct live identities denote distinct valid resources. No ambient held locks. Private fresh resources and providers honoring modeled identities, waits and staged exits",
       "No guarantee of fairness, termination, or external service progress"]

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

/-- Admission can rule out refusal at a generic call only when the default
    and all overrides have fixed exits. Keep those bodies for replay. -/
private def direct (graph : Checked) (name : String) : Result Checked := do
  let names ← Analysis.Reachable.reachableFromRoots [name] fun n => do
    let q ← graph.procedure n
    let calls := (← q.callSites).map Prod.fst
    let some bindings := graph.methods.lookup n | return calls
    if bindings.hasDefault && q.decl.fixedExit q.code then
      return calls ++ bindings.targets.map Prod.snd
    return calls
  return {graph with procs := ← names.mapM graph.procedure}

inductive Evidence where
  | standalone (files : Option Source.Files)
  | client (catalog : Correspondence.Catalog)
  | package (units : List Package.Unit) (sources : List Package.Admitted)

def waits (p : Checked) (name : String) : Result Value := do
  let (graph,_) ← p.prepareRoots name
  return interaction graph name

def recorded : String → Bool
  | "status" | "direction" | "comparison" | "firstUnsupported" | "counts" | "workers" | "requiresTicketEvidence" | "service" => true
  | "stage" | "stageTheorem" | "loweringError" | "semantics" | "preparedSemantics" | "inputClaims" => true
  | "pthreadLifetime" | "channelHistory" | "transactionHistory" | "observedPthreadCreation" | "ordinaryPthreadCreation" | "effectPromptTurns" | "effectSchedule" | "targetProfiles" | "targetFailure" | "promptTurns" | "workerSchedule" | "pendingProfiles" | "faultProfiles" | "serviceMode" | "serviceInput" | "launchProfiles" | "interpretationFailure" => true
  | "samePreflight" | "directSourceCallable" | "directTargetCallable" | "scheduleOptions" | "sourceEngine" | "targetEngine" | "sourceCallable" | "targetCallable" | "sourceDenial" | "targetDenial" | "callableComparison" => true
  | _ => false

def compact : Value → Value
  | .object fields => object (fields.filter fun (k,_) => recorded k)
  | v => v

/-- Count source instances and the bodies retained after specialization. -/
private def instanceClosure (graph : Checked) (named : List (ProcInstance × String)) : Value :=
  let result := proved
    ["ViveProofs.Packages.Instances.query", "ViveProofs.Packages.Instances.native",
     "ViveProofs.Packages.Instances.combined", "Vive.Core.CheckedProc.callSites_iff",
     "ViveProofs.Packages.Instances.query_workers", "ViveProofs.Packages.Instances.Workers.members"]
    ["The source instance inventory contains exactly the concrete root and all instances reachable through feasible calls and declared callbacks, once each",
     "Each call substitutes its caller's type arguments before method selection. Joint native roots need the union of their source instances",
     "The specialized worker list follows the call search from the selected roots in discovery order. A generated helper is present exactly when the search reaches it"]
    ["Resolved declarations and a concrete root. Reachability uses feasible control-flow edges in each graph before native optimization"]
  counted result [("sourceInstances", encode (if named.isEmpty then graph.procs.length else named.length)),
    ("specializedWorkers", encode graph.procs.length)]

def Evidence.reader (evidence : Evidence) (p : Checked) : Correspondence.Reader :=
  match evidence with
  | .standalone files => Correspondence.report files p
  | .client catalog => ⟨false,catalog,Correspondence.Selection.standalone p,p⟩
  | .package units sources => Correspondence.reportPackage units sources p

/-- Use the shared selection index on concrete roots. -/
def entryGraph (p : Checked) (reader : RootReader) (d : Proc) :
    Result (Checked × Correspondence.Selection.Names) :=
  if d.params.isEmpty && !d.isMethod then reader.select d.name else do pure (← direct p d.name, [])

private def waitReports (d : Proc) (graph : Checked) (name : String) (concrete : Bool) : Result (List (String × Value)) :=
  if !d.deadlockFree then pure []
  else if concrete then do
    pure [("progress",interaction graph name),("projectedProgress",← projectedProgress graph name)]
  else pure [("progress",unsupported graph name none "select a concrete worker to check its waits")]

/-- Assemble the named claims for the selected graph. Both JSON formats
    consume these same rows. -/
def proofRows (p graph : Checked) (correspondence : Correspondence.Reader) (d : Proc)
    (named : Correspondence.Selection.Names) (target : CheckedProc) : Result (List (String × Value)) := do
  let concrete := d.params.isEmpty && !d.isMethod
  let methods := graph.procs.find? fun r => (graph.methods.lookup r.decl.name).isSome
  let schedule := match methods with
    | some r => unsupported graph r.decl.name none "dispatch requires a concrete instance"
    | none => scheduler graph d.name
  let name := target.decl.name
  let checks : EntryChecks graph name := {}
  let waits ← waitReports d graph name concrete
  let packet := Correspondence.Lexical.packetCheck correspondence.catalog graph named name
  let units := products p graph name
  let service := serviceReports p graph correspondence named name
  let links := correspondence.claims graph named target checks packet
  return [("typing",typingReport graph name checks.types),("scheduler",schedule),
    ("workerSafety",← callPolicy graph d.name .concurrent), ("isolation",← callPolicy graph d.name .isolated)] ++
    (if concrete then [("instanceClosure",instanceClosure graph named)] else []) ++
    executionReports graph name checks ++ nativeReports graph name concrete checks correspondence.catalog units named packet links ++
    (service.map ServiceReports.entry).toList.map ("serviceExecution", ·) ++
    (service.map ServiceReports.wrapper).toList.map ("serviceWrapper", ·) ++
    (service.map ServiceReports.worker).toList.map ("serviceWorker", ·) ++
    publicReports p graph target checks.types units ++
    (renderedViews correspondence.catalog correspondence.input graph target checks.types units named).toList.map ("renderedViews", ·) ++
    (grantedViews p graph target units).toList.map ("grantedViews", ·) ++
    (renderedHost p graph target units).toList.map ("renderedHost", ·) ++
    resourceReports graph name units ++
    (librarySemantics graph target (some correspondence.catalog)).toList.map ("librarySemantics", ·) ++
    links ++ protocolReports graph name ++
    waits ++ (destinationWorker graph target).toList.map ("destinationWorker", ·)

/-- Share source loading and the specialization index across the selected
    roots. Compact inventories retain individual refusal sites. -/
def entries (p : Checked) (roots : List CheckedProc) (evidence : Evidence) (brief := false) : Result Value := do
  let correspondence := evidence.reader p
  let reader := p.rootReader
  let exports ← roots.mapM fun q => do
    let d := q.decl
    let concrete := d.params.isEmpty && !d.isMethod
    let (graph,named) ← entryGraph p reader d
    let names := Std.HashMap.ofList (named.map fun (i,n) => (n,i.spelling))
    let checked := if d.nativeLeaf.isSome || d.isMethod then ["declaration and signature"]
      else ["slot types and occupancy", "loans and access", "exit and disposal obligations",
            "call effects and type requirements", "protocol grants"]
    let bodies := graph.procs.map fun worker =>
      object [("procedure",encode worker.decl.name),("location",encode worker.decl.location),
              ("instance",encode (names.getD worker.decl.name worker.decl.name))]
    let target ← graph.procedure d.name
    let proofs ← proofRows p graph correspondence d named target
    let label := [("procedure",encode d.name),("sourceName",encode d.sourceName),("location",encode d.location)]
    if brief then
      return object (label ++ [("workers",encode graph.procs.length),
        ("proofs",object (proofs.map fun (k,v) => (k,compact v)))])
    return object <| label ++ [("graph",encode (if concrete then "concrete" else "declaration")),("bodies",encode bodies),
      ("checked",encode checked),("proofs",object proofs),
      ("nativeTrust",← nativeTrust graph)]
  return object [("exports",encode exports)]

private def exported (evidence : Evidence) (origin? : Option String) : String → Bool :=
  match evidence, origin? with
  | .standalone (some files), some root => (files.exportedFiles [root]).contains
  | _, _ => fun path => origin?.all (· == path)

def publicEntry (evidence : Evidence) (origin? : Option String) : CheckedProc → Bool :=
  let visible := exported evidence origin?
  fun q => !q.decl.isPrivate && visible q.decl.origin

def report (p : Checked) (name? : Option String) (origin? : Option String := none)
    (evidence : Evidence := .standalone none) : Result Value := do
  let roots ← match name? with
    | some name => pure [← p.procedure name]
    | none => pure (p.procs.filter (publicEntry evidence origin?))
  entries p roots evidence

def ownedByFile (path : String) (q : CheckedProc) : Bool :=
  q.decl.origin == path

def ownedByPackage (identity : String) (q : CheckedProc) : Bool :=
  (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")

/-- The local runtime bodies in declaration order, including private helpers. -/
def inventoryEntries (p : Checked) (owned : CheckedProc → Bool) : List CheckedProc :=
  p.procs.filter fun q => owned q && Typing.body q && q.decl.params.isEmpty

def inventory (p : Checked) (owned : CheckedProc → Bool) (evidence : Evidence) :=
  entries p (inventoryEntries p owned) evidence true

end Vive.Compiler.Coverage
