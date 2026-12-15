-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Guarantees
import Vive.Compiler.Service.Worker.Targets.Creation
import Vive.Compiler.Service.Worker.Targets.History
import Vive.Compiler.ProofReport.Claims

/-! Report the common guarantee of the label and effect executions
for the C profiles actually covered by the worker certificate. -/
namespace Vive.Compiler.Coverage.ServiceWorker
open Core ProofReport
open JsonOutput (Value encode)
open Service.Worker (Strength Orders Startup)
open Service.Worker.Targets (Family)
variable {c : Service.Product p trusted opts}

private def orderClaim : Strength → List String × List String
  | .stock => ([],[])
  | .solo =>
    (["Vive.Compiler.Service.Worker.Certificate.solo_order"],
     ["Every selector gives the same result at the checked C turn budget"])
  | .joined =>
    (["Vive.Compiler.Service.Worker.Schedules.Certificate.completed","Vive.Compiler.Service.Worker.Schedules.Certificate.reported",
      "Vive.Compiler.Service.Worker.Schedules.Certificate.fault","Vive.Compiler.Service.Worker.Schedules.Certificate.pending",
      "Vive.Compiler.Service.Worker.Schedules.Certificate.stranded"],
     ["Every finite return agrees with the stock source. A recurrent selector reaches the response for each terminating launch, and a prompt selector does so within the reported bound",
      "When the source is pending, every order has permanent nonreturn and a recurrent selector reaches a stationary blocked state"])
  | .recurrent => ([],["Every recurrent selector eventually reproduces a terminating source observation"])

private def orderClaims (labels : Strength) (effects : Option Strength) : List String × List String :=
  let (lemmas,claims) := orderClaim labels
  match effects with
  | none => (lemmas,claims)
  | some other =>
    if labels == other then (lemmas,claims) else
    let (ls,cs) := orderClaim other
    (lemmas++ls,claims.map ("With label steps, " ++ ·) ++ cs.map ("With effect steps, " ++ ·))

private def startupClaim : Startup → List String × List String
  | .solo =>
    (["Vive.Compiler.Service.Worker.Targets.Family.solo","Vive.Compiler.Service.Worker.Certificate.starting"],
     ["The solo C execution has the same public observation at the checked effect budget for every lane order and sequence of pthread creation outcomes"])
  | .independent =>
    (["Vive.Compiler.Service.Worker.Targets.Family.independent","Vive.Compiler.Service.Worker.Schedules.Independent.completed",
      "Vive.Compiler.Service.Worker.Schedules.Independent.exit_iff","Vive.Compiler.Service.Worker.Schedules.Independent.invocation"],
     ["Every completed C effect schedule agrees with the stock source when pthread creation can succeed or fail independently on each attempt",
      "In the worker model, exit 70 occurs precisely after refusal at a required create. A recurrent selector reaches the source report when every required create succeeds"])
  | .admission =>
    (["Vive.Compiler.Service.Worker.Targets.Family.admission","Vive.Compiler.Service.Worker.Outcomes.ByAdmission.exact_",
      "Vive.Compiler.Service.Worker.Outcomes.Independent.exit_iff","Vive.Compiler.Service.Worker.Outcomes.Independent.completes"],
     ["With independent creation outcomes the set of completed C effect reports equals the stock source reports under its two admission policies",
      "In the worker model, exit 70 occurs precisely after refusal at a required create. When the report set is nonempty, a recurrent selector produces a member if every required create succeeds"])
  | .assumed => ([],[])

private def creations (observed ordinary : Startup) :=
  let x := startupClaim observed
  if observed == ordinary then x
  else
    let y := startupClaim ordinary
    (x.1++y.1,x.2.map ("For observed C, " ++ ·.decapitalize) ++ y.2.map ("For ordinary C, " ++ ·.decapitalize))

private def allocationScope := [
  "Both machines start with the declared capabilities and vacant slots under the same launch flags, including the exact denial key. Each execution issues bank identities in its own order",
  s!"The reference budget is {Service.Worker.fuel} stock scheduler ticks. The stock C comparison uses {Service.Worker.fuel} turns, the turn index as selector, successful configuration and IEEE preflight, and successful pthread creation",
  "The little-endian LP64 model reads struct layouts and generated cleanup functions from the unit. The compiler, runtime and OS provide the modeled helper semantics, including storage for an admitted in-range allocation"]

private def counts (report : Value) (base : Orders c) :=
  -- Converting a solo certificate to stock would parse the portable backend again.
  let values := match base with
    | .solo v | .joined v _ | .fixed v => v.launches.values
  let pending := values.countP (fun x => (x.2.1.toOption.join).isNone)
  let faults := values.countP (fun x => (x.2.1.toOption.join).any (·.status == 2))
  let report := withField report "launchProfiles" (encode values.length)
  withField (withField report "pendingProfiles" (encode pending)) "faultProfiles" (encode faults)

private def scheduleFields (report : Value) (effects : Bool) (s : Strength) (bound : Nat) :=
  let report := withField report (if effects then "effectSchedule" else "workerSchedule") (encode s.name)
  if s == .joined then withField report (if effects then "effectPromptTurns" else "promptTurns") (encode bound) else report

private def lemmaNames := [
  "Vive.C.Service.Body.Parser.translation_found","Vive.Compiler.Service.Product.sameGrants",
  "Vive.C.Service.Body.Driver.worker_more","Vive.Compiler.Service.Worker.Certificate.result",
  "Vive.Compiler.Service.Worker.Certificate.invocation","Vive.Compiler.Service.Worker.Certificate.reported",
  "Vive.Compiler.Service.Worker.Certificate.fault","Vive.Compiler.Service.Worker.Certificate.pending",
  "Vive.Compiler.Service.Worker.Orders.invocation"]

private def observations := [
  "The complete parsed C caller and workers emit the decoded source report in observation mode. Terminal faults exit with status 2",
  "At the stock budgets a pending source corresponds to a live modeled C state. A completed C response persists at every larger turn budget"]

private def defaultOnly (cert : Orders c) (why : String) :=
  let (lemmas,claims) := orderClaim cert.strength
  let scope := ["The observation-enabled C profile selects portable branches of speed and word-order conditionals. Each turn advances a label, entry dispatch or scope transition"]
  let report := proved (lemmaNames++lemmas) (observations++claims) (scope++allocationScope)
  let report := scheduleFields (counts report cert) false cert.strength cert.bound
  withField (withField report "targetProfiles" (encode 1)) "targetFailure" (encode why)

private def allProfiles (proof : Family c) :=
  let label := Family.strength proof .label
  let effect := Family.strength proof .effect
  let lifetime := Family.pthreadLifetime proof
  let scopes := if lifetime then
      (["Vive.Compiler.Service.Worker.Targets.Family.threads","Vive.Compiler.Service.Worker.Threads.Certificate.owned",
        "Vive.Compiler.Service.Worker.Threads.Certificate.completed","Vive.C.Service.Body.Scheduling.Threads.Recorded.matched",
        "Vive.C.Service.Body.Scheduling.Threads.unique_join","Vive.C.Service.Body.Scheduling.Threads.History.borrowed",
        "Vive.C.Service.Body.Scheduling.Threads.Follows.retired","Vive.C.Service.Body.Scheduling.Threads.Recorded.acyclic",
        "Vive.Compiler.Service.Worker.Targets.Family.joinOrigin","Vive.C.Service.Body.Scheduling.Threads.Follows.trampoline",
        "Vive.Compiler.Service.Worker.Threads.Certificate.delivered","Vive.Compiler.Service.Worker.Threads.Certificate.joined",
        "Vive.Compiler.Service.Worker.Threads.Certificate.aborts","Vive.Compiler.Service.Worker.Targets.Family.abortOrigin",
        "Vive.C.Service.Body.Scheduling.Threads.Join.Requests.finite"],
       ["At every live effect prefix a created pthread has one owner. Its parent stack, captured arguments and automatic lifetime IDs are retained until retirement or process exit",
        "Each join matches an earlier creation and one invocation of each arm at the same scope and generation. The two return codes select the original caller's continuation after all descendants retire",
        "Each joined handle is traced to the same preprocessed C declaration, pthread_create with the frame address, cancellation-masked trampoline and pthread_join with its stored handle",
        "A parent may enter pthread_join while its child runs. Explicit join waits project to the same worker effects and preserve each finite response. A failed join or cancellation mask aborts at a parsed site with a live handle",
        "In every completed worker all created pthreads have been joined exactly once, including executions returning refusal. Ownership is acyclic and each join uses the caller's child"])
    else ([],[])
  let fifo := Family.channelHistory proof
  let reads := if fifo then
      (["Vive.Compiler.Service.Worker.Targets.Family.channel","Vive.Compiler.Service.Worker.Channel.Certificate.mutex",
        "Vive.Compiler.Service.Worker.Channel.Certificate.header","Vive.Compiler.Service.Worker.Channel.Certificate.called","Vive.C.Service.Body.Scheduling.Messages.Ledger.broadcast",
        "Vive.C.Service.Body.Scheduling.Messages.Payloads.pending"],
       ["Every native effect prefix projects to a mutex trace of the certified channel.h. Returns select their parsed successor, update the local observations and write the received output. A parked request retains its arguments and a later broadcast accompanies its becoming ready",
        "The printed send and receive sequences are the successful payloads in order. Closing the receiver discards the remaining suffix of at most one word"])
    else ([],[])
  let recorded := Family.transactionHistory proof
  let txn := if recorded then
      (["Vive.Compiler.Service.Worker.Targets.Family.transaction","Vive.Compiler.Service.Worker.Transaction.Certificate.records",
        "Vive.Compiler.Service.Worker.Transaction.Certificate.header","Vive.C.Service.Body.Scheduling.Transactions.Ledger.separated",
        "Vive.C.Service.Body.Scheduling.Transactions.Ledger.retired"],
       ["At each native effect prefix there is at most one delivered transaction submission and one finish or abort receipt. The receipt agrees with the application count",
        "Only one arm of each parallel site accesses the mutable transaction globals. Replaying the marked calls in a certified transaction.h reproduces the application count and stamped receipt"])
    else ([],[])
  let observed := Family.startup proof true
  let ordinary := Family.startup proof false
  let starts := creations observed ordinary
  let (lemmas,extra) := orderClaims label (some effect)
  let protection := if effect == Strength.joined then
      (["Vive.Compiler.Service.Worker.Schedules.Certificate.separated","Vive.Compiler.Service.Worker.Schedules.Certificate.protects",
        "Vive.Compiler.Service.Worker.Schedules.Certificate.publication","Vive.C.Service.Body.Scheduling.Publishing.Receipt.rendezvous"],
       ["At every reached fine-grained turn, live siblings have separate storage and the selected transition preserves its peers' stored contents",
        "At most one acquisition is blocked on the publication condition. The sole unlocked publication read follows the signal and a successful acquire on its own worker"])
    else ([],[])
  let names := lemmaNames ++ ["Vive.Compiler.Service.Worker.Targets.Family.invocation",
    "Vive.Compiler.Service.Worker.Targets.Family.offers","Vive.Compiler.Service.Worker.Targets.Family.joined"] ++ lemmas ++ protection.1 ++ starts.1 ++ txn.1 ++ reads.1 ++ scopes.1
  let claims := observations ++ ["In ordinary mode the process returns status 0 on success and 1 on ordinary refusal"] ++ extra ++ protection.2 ++ starts.2 ++ txn.2 ++ reads.2 ++ scopes.2
  let scope := ["Every combination of VIVE_OBSERVE enabled or disabled, optimization off or for speed or size, and word helpers portable, native order only or native with byte swap",
    "The label scheduler steps whole labels and scope transitions. The effect scheduler can select another worker on queued activation, each prefix operation and the final transfer. Schedule fields summarize the common guarantee across all target profiles",
    "Launch, pending and fault profile counts describe the observed portable label execution"] ++ allocationScope
  let report := counts (proved names claims scope) (proof {}).order
  let report := scheduleFields report false label (Family.bound proof .label)
  let report := scheduleFields report true effect (Family.bound proof .effect)
  let report := if lifetime then withField report "pthreadLifetime" (encode true) else report
  let report := if fifo then withField report "channelHistory" (encode true) else report
  let report := if recorded then withField report "transactionHistory" (encode true) else report
  let report := withField report "observedPthreadCreation" (encode observed.name)
  let report := withField report "ordinaryPthreadCreation" (encode ordinary.name)
  withField report "targetProfiles" (encode C.Service.Profile.all.length)

def describe (c : Service.Product p trusted opts) : Value :=
  match Service.Worker.Targets.certify c with
  | .ok proof => allProfiles proof
  | .error why => match Service.Worker.certify c with
    | .ok cert => defaultOnly cert why
    | .error e => unsupported c.graph "main" none e

end Vive.Compiler.Coverage.ServiceWorker
