-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Orders
import Vive.Compiler.Correspondence

/-! The service verdict compares the stock report at the original
entry with the graph selected for the issued C service wrapper.
An interpreted input supplies the additional source-to-linked result. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open Correspondence (Reader)
open JsonOutput (Value encode)

structure ServiceInput (reader : Reader) (graph : Checked) (named : Correspondence.Selection.Names) (linked : Checked) where
  selection : Correspondence.Selection.Validation reader.src reader.input graph named "main"
  prepared : Correspondence.Selection.validate reader.src reader.input graph named "main" = .ok selection
  whole : Correspondence.Whole.Certificate reader.catalog selection
  retained : Correspondence.Whole.certify reader.catalog selection = .ok whole
  public : Service.Same whole.meaning linked

def serviceInput (reader : Reader) (graph : Checked) (named : Correspondence.Selection.Names) (linked : Checked) :
    Result (ServiceInput reader graph named linked) := do
  match prepared : Correspondence.Selection.validate reader.src reader.input graph named "main" with
  | .error why => throw why
  | .ok v =>
    match retained : Correspondence.Whole.certify reader.catalog v with
    | .error why => throw why
    | .ok w => return ⟨v,prepared,w,retained,(← Service.compare w.meaning linked).down⟩

private def statement (interpreted : Bool) :=
  let lemmas := ["Vive.Compiler.Service.exact_iff","Vive.Compiler.Service.Product.reference",
    "Vive.Compiler.Service.Product.executable","Vive.Compiler.Service.Product.lowering"]
  let claims := ["The linked entry and the graph prepared for the emitted service have the same public service text or diagnostic",
    "The selected reference invocation uses the actual service option parser and the issued native executable contains the recorded service lowering",
    "The report comparison includes each row, bank, epoch, saved word and receipt, and the final protocol observations"]
  let scope := ["Every launch configuration, including any denial bank and epoch, at the public budget of 100000 stock scheduler ticks",
    "Both worker graphs are interpreted by Service.run with its declared grants, vacant slots, byte data and reference fallback for assembly",
    "The C worker semantics, C compiler, linked runtime and host are separate boundaries"]
  if interpreted then
    proved (lemmas ++ ["Vive.Compiler.Service.Product.interpreted","Vive.Compiler.Service.Product.source_reference"])
      (claims ++ ["The retained source interpretation has the same public report as both worker graphs"]) scope
  else proved lemmas claims scope

private def wrapperClaim (c : Service.Product p trusted opts) : Value :=
  match Service.Wrapper.certify c with
  | .error why => unsupported c.graph "main" none why
  | .ok _ =>
    conditional ["Vive.Compiler.Service.Wrapper.Image.definition","Vive.Compiler.Service.Wrapper.Image.target",
      "Vive.Compiler.Service.Wrapper.Verified.invocation","Vive.Compiler.Service.Wrapper.Verified.reported",
      "Vive.Compiler.Service.Wrapper.Verified.fault","Vive.C.Service.Wrapper.refused"]
      ["The unique main in the emitted service unit parses under both settings of VIVE_OBSERVE, calls the selected symbol with its ordered slot and bank addresses, and implements the declared masks and reporters",
       "With observation enabled the caller returns status zero and emits the decoded JSON service report, including release receipts, saved words and library results",
       "With observation disabled it returns zero on success and one on ordinary refusal. A terminal fault returns two in either mode",
       "A failed runtime configuration or applicable IEEE environment check returns two before the worker call"]
      ["For any parsed launch options, the prepared stock service worker returns or faults within its 100000 ticks",
       "After admission the C worker supplies the projected public slot values, banks, release stream and final library state of that worker result",
       "The C compiler and runtime realize the modeled configuration, storage, collection and reporting operations. JSON object fields are compared by name, and array order is observed"]

private def orderClaim {c : Service.Product p trusted opts} :
    Service.Worker.Orders c → String × List String × List String
  | .fixed _ => ("stock",[],[])
  | .solo _ =>
    ("any-selector",["Vive.Compiler.Service.Worker.Certificate.solo_order"],
      ["Every choice of native selector yields the same result at the stated C turn budget"])
  | .joined .. =>
    ("all-orders",["Vive.Compiler.Service.Worker.Schedules.Certificate.completed",
      "Vive.Compiler.Service.Worker.Schedules.Certificate.reported","Vive.Compiler.Service.Worker.Schedules.Certificate.fault",
      "Vive.Compiler.Service.Worker.Schedules.Certificate.pending","Vive.Compiler.Service.Worker.Schedules.Certificate.stranded"],
      ["Every completed native schedule has the reference response. Every recurrent selector reaches that response for a terminating launch, and the prompt selectors do so within the reported turn bound",
       "A launch that exhausts the reference budget stays pending on every native schedule and eventually reaches a stationary nonterminal state under recurrent selection"])

private def preparedWorker (c : Service.Product p trusted opts) : Value :=
  match Service.Worker.certify c with
  | .error why => unsupported c.graph "main" none why
  | .ok cert =>
    let (schedule,lemmas,additional) := orderClaim cert
    let report := proved (["Vive.C.Service.Body.Parser.found","Vive.C.Service.Body.Driver.worker_more",
      "Vive.Compiler.Service.Worker.Certificate.result","Vive.Compiler.Service.Worker.Certificate.invocation",
      "Vive.Compiler.Service.Worker.Certificate.reported","Vive.Compiler.Service.Worker.Certificate.fault",
      "Vive.Compiler.Service.Worker.Certificate.pending","Vive.Compiler.Service.Worker.Orders.invocation"] ++ lemmas)
      (["The observation-enabled main and all executed worker labels are parsed from the issued service unit",
       "Every successful Reference service report decodes to the structured output of the complete C model. A terminating fault takes process exit 2",
       "Every completed C outcome persists at all larger label budgets. A pending Reference observation at its public tick budget corresponds to a live or waiting modeled C state at its C turn budget"] ++ additional)
      ["Any common launch options under a successful runtime and applicable IEEE preflight. The comparison starts with vacant entry slots and its supplied grants",
       "The stock interpreter has 100000 ticks and the C model has 100000 turns counting labels, entry dispatch and scope transitions. The stock schedule uses the turn index as selector and pthread creation succeeds",
       "The observed LP64 profile selects portable branches of speed and word-order conditionals. Integer objects have a little-endian representation. The model reads nominal struct layouts and finalizers from the translation unit and uses the bank, collection and protocol helper contracts, including successful storage for an admitted in-range allocation. The compiler, runtime and operating system implement these operations"]
    let values := cert.stock.launches.values
    let pending := values.countP (fun x => (x.2.1.toOption.join).isNone)
    let faults := values.countP (fun x => (x.2.1.toOption.join).any (·.status == 2))
    let report := match cert with
      | .joined _ ordered => withField report "promptTurns" (encode ordered.budget)
      | _ => report
    let report := withField report "workerSchedule" (encode schedule)
    let report := withField report "launchProfiles" (encode values.length)
    withField (withField report "pendingProfiles" (encode pending)) "faultProfiles" (encode faults)

structure ServiceReports where
  entry : Value
  wrapper : Value
  worker : Value

def serviceReports (p graph : Checked) (reader : Reader) (named : Correspondence.Selection.Names) (name : String) : Option ServiceReports :=
  if name != "main" || !(Service.entry graph).isOk then none else
  let mode := if Service.selected p then "default" else "observe"
  let describe := fun report => withField report "serviceMode" (encode mode)
  match Service.product p with
  | .error why =>
    let no := describe (unsupported graph name none why)
    some ⟨no,no,no⟩
  | .ok c =>
    let claim := match serviceInput reader graph named c.graph with
      | .ok _ => withField (statement true) "serviceInput" (encode "interpreted")
      | .error why =>
        let claim := withField (statement false) "serviceInput" (encode "linked")
        withField claim "interpretationFailure" (encode why)
    let execution := withField claim "launchProfiles" (encode c.launches.values.length)
    some ⟨describe execution,describe (wrapperClaim c),describe (preparedWorker c)⟩

def serviceExecution (p graph : Checked) (reader : Reader) (named : Correspondence.Selection.Names) (name : String) : Option Value :=
  (serviceReports p graph reader named name).map ServiceReports.entry

end Vive.Compiler.Coverage
