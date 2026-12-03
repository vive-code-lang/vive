-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Reader
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Correspondence.Marked
open Core
open JsonOutput (Value object encode)

private partial def marks : Surface.Stmt → Nat
  | .usingOwner .. => 1
  | .branch _ y n => (y ++ n).foldl (fun total st => total + marks st) 0
  | .loop _ body | .count _ _ body | .patternBind _ _ _ body | .taskScope _ body =>
    body.foldl (fun total st => total + marks st) 0
  | .matchValue _ _ arms =>
    arms.foldl (fun total arm => arm.2.2.foldl (fun n st => n + marks st) total) 0
  | _ => 0

def count (c : Expression.Source) : Nat := Id.run do
  if c.adapter?.isSome then return 0
  let .function f := c.fn.decl.value | return 0
  let .statements body := f.body | return 0
  return body.foldl (fun total st => total + marks st) 0

private def proven : Value := ProofReport.proved
  ["Vive.Compiler.Correspondence.Marked.history_iff",
   "Vive.Compiler.Correspondence.Marked.Certificate.partialOrder",
   "Vive.Compiler.Correspondence.Marked.Certificate.partialOutcome"]
  ["At the first refusal in the leading sequence of marked acquisitions, each earlier owner is passed to its designated finalizer exactly once, in reverse acquisition order",
   "The caller carries the primary error through each terminal. A refusing replace terminal supplies the next error, including zero",
   "An out-of-domain error or active terminal word causes the remaining finalizers to run on the trap continuation"]
  ["Resolved source declarations, provider interfaces and scalar ABI. Active payloads have word shape",
   "A completed ordinary serial Reference invocation with the declared arity. The claim covers the first refusal in the certified acquisition prefix"]

private def prefixClaim (c : Expression.Source) (q : CheckedProc) (marked : Nat) : Value := Id.run do
  let (result, reached) := match certify c q with
    | .ok proof => (proven, proof.plan.scopes.length)
    | .error why => (ProofReport.unsupportedAt q.decl.name (some q.decl) none why, 0)
  let counts := object [("leadingAcquisitions", encode reached), ("markedBindings", encode marked)]
  let .object fields := result | return result
  return object (fields ++ [("counts", counts)])

private def bodyClaim (c : Expression.Source) (q : CheckedProc) : Value :=
  match Body.certify c q with
  | .error why => ProofReport.unsupportedAt q.decl.name (some q.decl) none why
  | .ok _ => ProofReport.proved
    ["Vive.Compiler.Correspondence.Marked.Body.Certificate.execution",
     "Vive.Compiler.Correspondence.Marked.Body.Evaluates.unique",
     "Vive.Compiler.Correspondence.Marked.Body.Responds.disposition",
     "Vive.Compiler.Correspondence.Marked.Body.fits_exact",
     "Vive.Compiler.Correspondence.Marked.Body.iteration"]
    ["Direct calls arise from the resolved source in lexical order, with the expected arguments. Their replies determine the branch and the value of each edited owner",
     "A propagation or explicit error starts cleanup with the owners remaining after operand evaluation and transfer",
     "Each remaining marked owner reaches its designated finalizer exactly once in reverse acquisition order. A refusing replace terminal supplies the next error",
     "Checked malformed payloads switch to trap cleanup. The public result matches the success value, carried error or trap of this source invocation"]
    ["Resolved source annotations, selected helper names and declared provider contracts, including parameter modes and active word shapes. Results from selected helpers use their declared layout",
     "A completed ordinary serial Reference invocation with the declared arity. Helper bodies are observed through their actual calls and replies"]

def claims (c : Expression.Source) (q : CheckedProc) : List (String × Value) :=
  let marked := count c
  if marked == 0 then [] else
    [("markedAcquisition", prefixClaim c q marked), ("markedCleanup", bodyClaim c q)]

end Vive.Compiler.Correspondence.Marked
