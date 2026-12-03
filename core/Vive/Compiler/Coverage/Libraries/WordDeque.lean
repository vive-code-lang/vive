-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordDeque.Read.Reader
import Vive.Core.Reference.Library.WordDeque.Init.Reader
import Vive.Core.Reference.Library.WordDeque.Acquire.Binding
import Vive.Core.Reference.Library.WordDeque.Iter.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def dequeAssumptions :=
  ["A ring with length ≤ capacity ≤ 2^63 and head < capacity (head = 0 at zero capacity). Its sparse backing contains exactly its logical words in circular order",
   "Word scalar inputs and fresh outputs"]

private def claim (q : String) (meaning : String) (fixed : Nat) :=
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordDeque.Ring.Valid.indexed"] [meaning] dequeAssumptions
  operation "S-LIBRARY-030" ("deque." ++ q) (withField spec "referenceInstructionBound" (encode fixed))

private def dequeRead (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Read.Query.all do
    if let some c := WordDeque.Read.certify? p proc q then
      let meaning := match q with
        | .len => "Returns the number of live elements, preserving the exact view and memory"
        | .capacity => "Returns the number of physical slots, preserving the exact view and memory"
        | .get => "Returns the word at the logical index or Err(0) after the live prefix. Preserves the exact view, index and memory"
        | .release => "Returns Ok(0), consumes the owner and subtracts its backing capacity from held memory"
      return claim q.name meaning c.worker.cost.fixed
  none

private def dequeInit (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordDeque.Init.certify? p proc
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordDeque.Init.Request.success",
    "Vive.Core.Reference.Library.WordDeque.Init.Request.oversize"]
    ["Returns an empty deque with the least sufficient initial capacity, zero or a power of two through 2^63",
     "An oversized request refuses before allocation. The policy determines every other allocation outcome and the exact final memory"]
    ["A word capacity and a fresh result slot"]
  return operation "S-LIBRARY-030" "deque.init" (withField spec "referenceInstructionBound" (encode c.worker.cost.fixed))

private def dequeAcquire (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Acquire.Operation.all do
    if let some c := WordDeque.Acquire.certify? p proc q then
      let spec := proved ["Vive.Core.Reference.Library.WordDeque.Acquire.Certificate.entered",
        "Vive.Core.Reference.Library.WordDeque.Acquire.carries",
        "Vive.Core.Reference.Library.Adapter.Implementation.executes"]
        ["The selected producer publishes the exact half-open iterator window at the match-arm entry. Invalid endpoints leave the role slot vacant",
         "The scoped observer returns the requested window length or Err(0), preserving the parent view, scalar snapshots and memory"]
        dequeAssumptions
      return operation "S-LOAN-003" ("deque." ++ q.name)
        (withField spec "referenceInstructionBound" (encode c.observer.worker.cost.fixed))
  none

private def dequeIter (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Iter.Operation.all do
    if let some c := WordDeque.Iter.certify? p proc q then
      let meaning := match q with
        | .len => "Returns the number of words remaining in the anchored interval"
        | .next => "Reports the first remaining word and retains the tail, returning Err(0) on exhaustion"
        | .back => "Reports the last remaining word and retains the prefix, returning Err(0) on exhaustion"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Iter.Operation.valid"]
        [meaning,"Retains the parent view, the exact valid remaining window and all memory"]
        (dequeAssumptions ++ ["An anchored half-open interval in the same deque, with first ≤ stop ≤ length"])
      return operation "S-LOAN-003" ("deque." ++ q.name)
        (withField spec "referenceInstructionBound" (encode c.worker.cost.fixed))
  none

def deque? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.named "Deque" [.word])) => dequeRead p proc <|> dequeAcquire p proc <|> dequeIter p proc
  | some (Ty.named "Deque" [.word]) => dequeRead p proc
  | some Ty.word => dequeInit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
