-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Graph
import Vive.Compiler.Correspondence.Marked.Body.Sites
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.Marked
open Core
open JsonOutput (Value object encode)

private def proven (prefix_ sites : Bool) : Value :=
  let leadingTheorems := if prefix_ then
    ["Vive.Compiler.Correspondence.Marked.Certificate.partialRequest",
     "Vive.Compiler.Correspondence.Marked.Certificate.partialOrder",
     "Vive.Compiler.Correspondence.Marked.Certificate.partialOutcome"] else []
  let leadingClaim := if prefix_ then
    ["At the first refusal in the leading sequence of marked acquisitions, each earlier owner is passed to its designated finalizer exactly once, in reverse acquisition order",
     "The caller carries the primary error through each terminal. A refusing replace terminal supplies the next error, including zero",
     "An out-of-domain error or active terminal word causes the remaining finalizers to run on the trap continuation"] else []
  let siteTheorems := if sites then
    ["Vive.Compiler.Correspondence.Marked.Body.Certificate.acquisitions",
     "Vive.Compiler.Correspondence.Marked.Body.adoptValue_installs",
     "Vive.Compiler.Correspondence.Marked.Body.Journey.adoption",
     "Vive.Compiler.Correspondence.Marked.Body.Journey.declined",
     "Vive.Compiler.Correspondence.Marked.Body.receipt_stack",
     "Vive.Compiler.Correspondence.Marked.Body.Enrollment.fromReply",
     "Vive.Compiler.Correspondence.Marked.Body.Journey.history",
     "Vive.Compiler.Correspondence.Marked.Finalized.sends"] else []
  let siteClaim := if sites then
    ["The complete history interleaves direct replies with marked installations at their lexical sites, including successive visits inside loops",
     "An accepted owner moves from its provisional place to the head of the terminal stack with its designated finalizer and policy",
     "At a refused marked binding, the cleanup suffix supplies the current values to their terminals in stack order. The caller folds keep and replace over the primary error and cleanup replies"] else []
  ProofReport.proved (["Vive.Compiler.Correspondence.Marked.history_iff"] ++ leadingTheorems ++ siteTheorems)
    (leadingClaim ++ siteClaim)
    ["Resolved source declarations and provider interfaces. Active scalar payloads have word shape",
     "An ordinary serial Reference invocation with the declared arity. The leading prefix also covers preparation of each observed request"]

private def acquisitionClaim (c : Expression.Source) (q : CheckedProc) (marked : Nat)
    (body : Result (Invocation.Certificate c q scope)) : Value :=
  let sites := match body with
    | .ok (.body _) => true
    | .ok (.counted _) => (Body.certifyAt c q scope .phases).isOk
    | _ => false
  let (result, leading) := match certify c q with
    | .ok proof => (proven true sites, proof.plan.scopes.length)
    | .error why => (if sites then proven false true else ProofReport.unsupportedAt q.decl.name (some q.decl) none why,0)
  let counts := object [("leadingAcquisitions", encode leading),("siteAcquisitions", encode (if sites then marked else 0)),
    ("markedBindings", encode marked)]
  ProofReport.withField result "counts" counts

private def bodyClaim (c : Expression.Source) (q : CheckedProc) (scope : Scope)
    (body : Result (Invocation.Certificate c q scope) := Invocation.certify c q scope) : Value :=
  match body with
  | .error why => ProofReport.unsupportedAt q.decl.name (some q.decl) none why
  | .ok cert =>
    let method := match cert with
      | .body _ =>
        ["Vive.Compiler.Correspondence.Marked.Body.Certificate.execution",
         "Vive.Compiler.Correspondence.Marked.Body.Certificate.issues"]
      | .series _ =>
        ["Vive.Compiler.Correspondence.Marked.Series.Certificate.execution",
         "Vive.Compiler.Correspondence.Marked.Series.Certificate.performs",
         "Vive.Compiler.Correspondence.Marked.Series.pieces_exact"]
      | .counted _ =>
        ["Vive.Compiler.Correspondence.Marked.Counted.Certificate.execution",
         "Vive.Compiler.Correspondence.Marked.Counted.Certificate.performs",
         "Vive.Compiler.Correspondence.Marked.Counted.Performs.observation",
         "Vive.Compiler.Correspondence.Marked.Counted.Rounds.index",
         "Vive.Compiler.Correspondence.Marked.Cursor.Advances.decreases"]
    ProofReport.proved (method ++
    ["Vive.Compiler.Correspondence.Marked.Body.Issues.terminal",
     "Vive.Compiler.Correspondence.Marked.Body.Evaluates.unique",
     "Vive.Compiler.Correspondence.Marked.Body.Responds.disposition",
     "Vive.Compiler.Correspondence.Marked.Body.Responds.residentsFirst",
     "Vive.Compiler.Correspondence.Marked.Body.Issues.residentsFirst",
     "Vive.Compiler.Correspondence.Marked.release_effect",
     "Vive.Compiler.Correspondence.Marked.Body.State.transferredPrefix",
     "Vive.Compiler.Correspondence.Marked.Body.ask_permitted",
     "Vive.Compiler.Correspondence.Marked.Body.give_once",
     "Vive.Compiler.Correspondence.Marked.Body.leave_permitted",
     "Vive.Compiler.Correspondence.Marked.Body.State.markedOnError",
     "Vive.Compiler.Correspondence.Marked.Body.State.terminalValues",
     "Vive.Compiler.Correspondence.Marked.Atom.member_value",
     "Vive.Compiler.Correspondence.Marked.Body.State.installed",
     "Vive.Compiler.Correspondence.Marked.Unwind.active_sequence",
     "Vive.Compiler.Correspondence.Marked.Unwind.finalized",
     "Vive.Compiler.Correspondence.Marked.Body.Issues.unwindRequest",
     "Vive.Compiler.Correspondence.Marked.Ports.written",
     "Vive.Compiler.Correspondence.Marked.Body.fits_exact",
     "Vive.Compiler.Correspondence.Marked.Body.signedAdd_exact",
     "Vive.Compiler.Correspondence.Marked.Body.signedSub_exact",
     "Vive.Compiler.Correspondence.Marked.Domain.signed_range",
     "Vive.Compiler.Correspondence.Marked.Atom.window_value",
     "Vive.Compiler.Correspondence.Marked.Atom.element_value",
     "Vive.Compiler.Correspondence.Marked.Body.iteration",
     "Vive.Compiler.Correspondence.Marked.Body.Procedure.visits",
     "Vive.Compiler.Correspondence.Marked.Observes.sized",
     "Vive.Compiler.Correspondence.Marked.Body.State.ownersPreserved",
     "Vive.Compiler.Correspondence.Marked.Body.handoff_preserves",
     "Vive.Compiler.Correspondence.Marked.Body.count_preserves",
     "Vive.Compiler.Correspondence.Marked.Body.Issues.copiedWord",
     "Vive.Compiler.Correspondence.Marked.Saved.recovered"])
    ["Direct calls arise from the resolved source in lexical order, with the expected arguments. Their replies determine the branch and the value of each edited owner",
     "Taking arguments are distinct and jointly transfer the innermost group of live duties. Each explicit owner has the nominal type required by its formal",
     "A propagation or explicit error starts cleanup with the owners remaining after operand evaluation and transfer",
     "An iterator that lends its item as a word reference releases that exact reference after taking its scalar value",
     "Active resident loans and their locally opened parent adapters are released from the innermost outward before the first owner terminal",
     "A modeled trap finalizes each live duty in reverse acquisition order. A taking argument leaves the pending stack before either reply",
     "At a recurrent while condition, each completed round transfers the current lexical bindings and owner values to the next visit. The last round explains the reached request or return",
     "Opening an owning product or active alternative charges its fields before scalar checks. Trap cleanup visits active owning fields in reverse declaration order, using their actual values",
     "An ordinary error requires prior disposition of unmarked owners. Each remaining marked owner reaches its designated finalizer. A refusing replace terminal supplies the next error",
     "Checked malformed payloads switch to trap cleanup. The public result matches the success value, carried error or trap of this source invocation"]
    ["Resolved source annotations, selected helper names and declared provider contracts, including parameter modes and active word shapes. Results from selected helpers use their declared layout",
     "An ordinary serial Reference invocation with the declared arity. Requests are observed at call preparation and publication at the worker return"]

def claims (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) : List (String × Value) :=
  let marked := count c
  if marked == 0 then
    if involves c then [("ownerLifecycle",bodyClaim c q scope)] else []
  else
    let checked := Invocation.certify c q scope
    [("markedAcquisition", acquisitionClaim c q marked checked), ("markedCleanup", bodyClaim c q scope checked)]

/-- Quickly rule out graphs with only Core or framed definitions before
specializing the retained bodies and validating their protocols. -/
def hasOwners (catalog : Catalog) (named : Selection.Names) (graph : Checked) :=
  let eligible := fun name => match catalog name with
    | .ok (some (.value c)) => count c != 0 || involves c
    | _ => false
  if named.isEmpty then graph.procs.any fun p => eligible p.decl.name
  else named.any fun (i, _) => eligible i.name

private def graphResult (key : String) (q : CheckedProc) (result : Graph.Scan P) : List (String × Value) := Id.run do
  if result.workers.isEmpty then return []
  let claim := match result.checked with
    | .error why => ProofReport.unsupportedAt q.decl.name (some q.decl) none why
    | .ok _ => ProofReport.proved
      ["Vive.Compiler.Correspondence.Marked.Graph.Certificate.atReturn",
       "Vive.Compiler.Correspondence.Marked.Graph.Certificate.atRequest",
       "Vive.Compiler.Correspondence.Marked.Graph.Certificate.atRelease",
       "Vive.Compiler.Correspondence.Marked.Body.Issues.residentsFirst",
       "Vive.Compiler.Correspondence.Marked.Body.Issues.terminal",
       "Vive.Compiler.Correspondence.Marked.Body.Responds.disposition"]
      ["At each prepared call in a listed worker, the target and arguments follow the lexical body or take the next owner to its terminal, before the callee replies",
       "At each reached return of a listed worker, its calls follow the worker's own lexical evaluation and cleanup protocol with the actual arguments of that invocation",
       "Active residents and locally opened adapters are released before owner cleanup, in lexical order",
       "Pending owners reach their finalizers in reverse acquisition order with the specified error precedence. The rule applies at any call depth, including while another caller is suspended"]
      ["Retained, resolved brace definitions and declared provider contracts with the selected helper layouts and active word shapes",
       "Any finite ordinary serial Reference prefix from a selected root with the declared arity. The claim applies at a prepared call or reached worker return"]
  let .object fields := claim | return []
  let workers := result.workers.map fun w => object [("name",encode w.name),("markedBindings",encode w.bindings),
    ("protocol",encode w.method)]
  return [(key,object (fields ++ [("workers",.array workers)]))]

def graphClaim (catalog : Catalog) (named : Selection.Names) (p : Checked) (q : CheckedProc) :
    List (String × Value) := Id.run do
  unless hasOwners catalog named p do return []
  let all_ := Graph.scan catalog named p .owners
  let broad := graphResult "ownerWorkers" q all_
  if all_.workers.any (·.bindings > 0) then
    return broad ++ graphResult "markedWorkers" q (Graph.marked all_)
  return broad

end Vive.Compiler.Correspondence.Marked
