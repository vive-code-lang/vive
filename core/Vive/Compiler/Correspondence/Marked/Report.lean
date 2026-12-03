-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Outcome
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

def claims (c : Expression.Source) (q : CheckedProc) : List (String × Value) := Id.run do
  let marked := count c
  if marked == 0 then return []
  let (result, reached) := match certify c q with
    | .ok proof => (proven, proof.plan.scopes.length)
    | .error why => (ProofReport.unsupportedAt q.decl.name (some q.decl) none why, 0)
  let counts := object [("leadingAcquisitions", encode reached), ("markedBindings", encode marked)]
  let .object fields := result | return [("markedAcquisition", result)]
  return [("markedAcquisition", object (fields ++ [("counts", counts)]))]

end Vive.Compiler.Correspondence.Marked
