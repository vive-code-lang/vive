-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.LibraryProtocols
import Vive.Compiler.Service
import Vive.Core.Reference.Interleaving.Authority.Check
import Vive.Core.Reference.Interleaving.Waiting.Network.Completion

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def counts (p : Checked) : List (String × Value) :=
  let bodies := p.procs.countP (·.decl.capabilities.used)
  let (ops,joins) := p.procs.foldl (fun count q =>
    q.code.foldl (fun (ops,joins) ins => match ins with
      | .step (.protocol _) .. => (ops+1,joins)
      | .step .joinStart .. => (ops,joins+1)
      | _ => (ops,joins)) count) (0,0)
  [("grantBodies",encode bodies),("protocolOps",encode ops),("joins",encode joins)]

private def execution := proved
  ["Vive.Core.Reference.Interleaving.Authority.certify_iff",
   "Vive.Core.Reference.Interleaving.Authority.Ready.path",
   "Vive.Core.Reference.Interleaving.Authority.Trace.replayed",
   "Vive.Core.Reference.Interleaving.Authority.Ready.runnable",
   "Vive.Core.Reference.Interleaving.Authority.protocol_progress"]
  ["The selected Core graph has a valid protocol plan for the Reference scheduler",
   "The grants in each live frame match the control point through data instructions, calls, joined workers and hosted replies",
   "Replaying only the selected protocol instructions with their actual operands and inputs recovers the shared protocol stores",
   "Authorized grant partitions and joins succeed. A protocol step can wait or advance when its send operand is available"]
  ["A represented initial grant state and valid protocol stores. The plan uses the graph with Reference assembly refusal",
   "Successful finite prefixes. The delivery, acknowledgment, cancellation and scheduling inputs can vary at each turn"]

open Reference.Interleaving in
private def internalProgress (p : Checked) (name : String) (auth : Authority.Plan p) : Value :=
  match resolved : p.findProc? name with
  | none => unsupported p name none "missing procedure"
  | some q =>
    if q.decl.capabilities.entry.model != (Runnable.grants q).entry then
      unsupported p name none "entry requires grants in an intermediate state"
    else match Waiting.certify p q with
      | .error why => unsupported p name none why
      | .ok witness =>
        let body : Report := fun proof facts given => proved
          (["Vive.Core.Reference.Interleaving.Waiting.Certificate.paths",
            "Vive.Core.Reference.Interleaving.Waiting.deadlocked_iff",
            "Vive.Core.Reference.Interleaving.Waiting.stalled_iff"] ++ proof)
          (["At every reached state and for every service configuration, some selector tick avoids an internal protocol wait",
            "Every interval of 2^d consecutive tick values includes such a selection, where d is the depth of pending joins"] ++ facts)
          (["Fresh initial grants and successful Reference or hosted prefixes. Scheduling inputs and policy may vary between turns",
            "The waits considered here are blocking FIFO operations and publication polls. Provider replies depend on the environment"] ++ given)
        match witness with
        | .direct _ => body [] [] []
        | .network c =>
          let counts := [("controlStates",encode c.states.length)]
          match Waiting.Network.bound? p.declarations p name q resolved auth c with
          | none => counted (body [] [] []) counts
          | some fuel =>
            let service := name == "main" && (Service.entry p).isOk && fuel.val ≤ Service.Worker.fuel
            let report := body
              (["Vive.Core.Reference.Interleaving.Waiting.Network.Budget.complete",
                "Vive.Core.Reference.Interleaving.Waiting.Network.Completion.recurrent"] ++
                if service then ["Vive.Core.Reference.Interleaving.Waiting.Network.Completion.service"] else [])
              ([s!"For any fixed configuration and allocator, the Reference scheduler returns a declared outcome with fuel at least {fuel.val}",
                "Any tick stream whose every suffix visits every possible selector residue eventually reaches a declared return"] ++
                if service then ["The service runner returns its observation for every service configuration"] else [])
              ["The completion bound applies to entry values with the declared occupancy and physical layouts"]
            counted report (counts ++ [("sufficientTicks",encode fuel.val)])

private def retirement (p : Checked) : Value :=
  match Service.entry p, Reference.Interleaving.Authority.certifyUnwind p with
  | .error why, _ => unsupported p "main" none why
  | _, .error e => unsupported p e.procedure e.pc e.reason
  | .ok (_, grants), .ok _ =>
    let delivery := if grants.transaction then
      ["The transaction has exactly one live owner or settlement receipt across active workers and parked callers at every prefix",
       "Every transaction request follows the settlement grammar and its history determines the store, including pending delivery",
       "An uncertain submit must reconcile before another attempt or abandonment. Polling cancellation preserves the pending phase",
       "A complete history can retry negatively reconciled attempts and ends with one receipt. A lost acknowledgment after delivery requires reconciliation and settlement as applied"]
      else []
    let receipts := if grants.transaction then
      ["ViveProofs.Protocols.Reference.custody",
       "Vive.Core.Reference.Interleaving.Authority.request_path",
       "Vive.Core.Reference.Interleaving.Authority.pending_reconcile",
       "Vive.Core.Reference.Interleaving.Authority.stop_grammar",
       "Vive.Core.Reference.Interleaving.Authority.lost_ack_stop"]
      else []
    proved (["Vive.Core.Reference.Interleaving.Authority.certifyUnwind_iff",
             "Vive.Core.Reference.Interleaving.Authority.service_stop",
             "Vive.Core.Reference.Interleaving.Authority.service_report"] ++ receipts)
      (["Every reported stop closes and drains the FIFO and observes any granted publication",
        "A mandatory publication or transaction excludes explicit faults across the entire task tree"] ++ delivery)
      (["Service entry supplies fresh grants and checks both exits. The fault classification is valid at reachable grant contexts",
        "Retirement applies when the scheduler reports a stop"] ++
        if grants.transaction then ["A negative reconciliation is authoritative and excludes later delivery of that attempt"] else [])

/-- Report the grant claim for a graph with protocols or joined work.
    Service retirement additionally requires a grant-bearing main. -/
def protocolReports (graph : Checked) (name : String) : List (String × Value) :=
  libraryProtocolReports graph ++
  if !Typing.protocols graph then [] else
  let p := graph.declineAssembly
  let main := name == "main" && (p.findProc? "main").any (·.decl.capabilities.used)
  let (prefix_,progress_,closed) := match Reference.Interleaving.Authority.certify p with
    | .error e =>
      let gap := unsupported p e.procedure e.pc e.reason
      (gap,gap,if main then some gap else none)
    | .ok auth => (execution,internalProgress p name auth,if main then some (retirement p) else none)
  ("protocolExecution",counted prefix_ (counts p)) :: ("protocolProgress",progress_) :: closed.toList.map ("protocolRetirement",·)

end Vive.Compiler.Coverage
