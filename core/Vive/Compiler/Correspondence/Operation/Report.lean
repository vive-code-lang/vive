-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Execution
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.Operation
open Core
open JsonOutput (Value)

private def proved (retains both : Bool) : Value :=
  let extra := if both then
    ["Vive.Compiler.Correspondence.Operation.Execution.Certificate.emits_iff",
     "Vive.Compiler.Correspondence.Operation.Execution.Certificate.tree_iff",
     "Vive.Compiler.Correspondence.Operation.Execution.Certificate.request_iff",
     "Vive.Compiler.Correspondence.Operation.Execution.Certificate.interruptions",
     "ViveProofs.Ownership.Divergence.operation_iff",
     "Vive.Compiler.Correspondence.Operation.Execution.original",
     "Vive.Compiler.Correspondence.Operation.Execution.roleSlots",
     "Vive.Compiler.Correspondence.Marked.Exchange.replace_of_run",
     "Vive.Compiler.Correspondence.Marked.Exchange.run_of_replace"] ++
      if retains then ["Vive.Compiler.Correspondence.Operation.Execution.Certificate.retains"] else []
    else []
  let claim := if both then
    ["A finite execution of the private role protocol exists exactly when the selected Reference worker returns the same outcome, full declared role vector, final memory and provider state",
     "The ordered tree agrees at every response, including each nested private operation, public roles, memory and provider state",
     "A prepared request agrees on prior public replies, target, arguments and the state at the request",
     "A blocked prefix agrees on its request and final states. Each explicit fault originates in an opaque local worker, preserves its diagnostic and host state and releases the saved caller frames in the exact order of the pending lexical calls",
     "The lexical protocol admits an infinite execution exactly when the invocation has an infinite serial Reference instruction stream. Opaque local workers supply their own divergence at the prepared inputs"]
    else []
  let conditions := if both then ["Declared input shapes and occupancy and native responses meeting the declared payload contracts"] else []
  let report := ProofReport.proved
    (extra ++ ["Vive.Compiler.Correspondence.Operation.client_source",
     "Vive.Compiler.Correspondence.Operation.Certificate.execution",
     "Vive.Compiler.Correspondence.Operation.Certificate.follows",
     "Vive.Compiler.Correspondence.Operation.Represents.anchor",
     "Vive.Compiler.Correspondence.Operation.initial",
     "Vive.Compiler.Correspondence.Operation.forwarded",
     "Vive.Compiler.Correspondence.Operation.State.unique",
     "Vive.Compiler.Correspondence.Operation.Dispatch.exactRoot",
     "Vive.Compiler.Correspondence.Operation.Dispatch.anchored",
     "Vive.Compiler.Correspondence.Operation.Dispatch.receives",
     "Vive.Compiler.Correspondence.Operation.Dispatch.returned",
     "Vive.Compiler.Correspondence.Operation.Dispatch.ambient",
     "Vive.Compiler.Correspondence.Operation.Dispatch.sharedFrame",
     "Vive.Compiler.Correspondence.Operation.publish_complete",
     "Vive.Compiler.Correspondence.Operation.Final.published",
     "Vive.Compiler.Correspondence.Marked.Observes.exchanges"] ++
     if retains then ["Vive.Compiler.Correspondence.Operation.Certificate.identity",
       "Vive.Compiler.Correspondence.Operation.Certificate.originalRoot"] else [])
    (claim ++ ["The private declaration selects its first provider and supplies the named literal words. Additional selectors introduce inputs anchored to the original root",
     "Each requested operation receives the values of distinct lexical roles in formal order. Its physical role types, exact roots and three occupancy masks match its declaration",
     "Each reply selects the declared continuation and returns its roles to the corresponding places. Untouched roles retain their values. An inferred input is the unique live match for its type and root",
     "An indexed exchange on a word buffer records its supplied index and item. Success returns the former item and updated buffer. Refusal preserves both operands",
     "The returned outcome and all public slot values follow the lexical branch, explicit return or terminal handler. An explicit return accounts for every live role exactly once, including the implicit root"] ++
     if retains then ["For a live entry root, its original physical value is present in the selected root position on every provider request and reply, and on both wrapper exits"] else [])
    (conditions ++ ["Parsed private operation syntax, selected provider interfaces and the caller's declared arity. Physical role contents use the declared shapes and providers meet their stated occupancy contracts",
     "An ordinary serial Reference invocation. Calls, indexed exchanges, buffer drops and the return are observations in the selected worker"])
  ProofReport.withField report "direction" (JsonOutput.encode (if both then "equivalence" else "referenceToSource"))

def claims (catalog : Catalog) (named : Selection.Names) (p : Checked) (q : CheckedProc) :
    List (String × Value) := Id.run do
  let .ok (some (.framed source)) := Whole.read catalog named q.decl.name | return []
  let some u := source.operation? | return []
  let claim := match Execution.select catalog named p q.decl.name with
    | .ok result => proved result.2.stored.meaning.retains true
    | .error _ =>
      match certify (client u source.resolve named) p q with
      | .ok cert => proved cert.retains false
      | .error reason => ProofReport.unsupportedAt q.decl.name (some q.decl) none reason
  return [("operationRoles",claim)]

end Vive.Compiler.Correspondence.Operation
