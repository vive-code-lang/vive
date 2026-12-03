-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Identity
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Correspondence.Operation
open Core
open JsonOutput (Value)

private def proved (retains : Bool) : Value := ProofReport.proved
  (["Vive.Compiler.Correspondence.Operation.client_source",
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
  (["The private declaration selects its first provider and supplies the named literal words. Additional selectors introduce inputs anchored to the original root",
   "Each requested operation receives the values of distinct lexical roles in formal order. Its physical role types, exact roots and three occupancy masks match its declaration",
   "Each reply selects the declared continuation and returns its roles to the corresponding places. Untouched roles retain their values. An inferred input is the unique live match for its type and root",
   "An indexed exchange on a word buffer records its supplied index and item. Success returns the former item and updated buffer. Refusal preserves both operands",
   "The returned outcome and all public slot values follow the lexical branch, explicit return or terminal handler. An explicit return accounts for every live role exactly once, including the implicit root"] ++
   if retains then ["For a live entry root, its original physical value is present in the selected root position on every provider request and reply, and on both wrapper exits"] else [])
  ["Parsed private operation syntax, selected provider interfaces and the caller's declared arity. Physical role contents use the declared shapes and providers meet their stated occupancy contracts",
   "An ordinary serial Reference invocation. Calls, indexed exchanges, buffer drops and the return are observations in the selected worker"]

def claims (catalog : Catalog) (named : Selection.Names) (p : Checked) (q : CheckedProc) :
    List (String × Value) := Id.run do
  let .ok (some (.framed source)) := Whole.read catalog named q.decl.name | return []
  let some u := source.operation? | return []
  let claim := match certify (client u source.resolve named) p q with
    | .ok cert => proved cert.retains
    | .error reason => ProofReport.unsupportedAt q.decl.name (some q.decl) none reason
  return [("operationRoles",claim)]

end Vive.Compiler.Correspondence.Operation
