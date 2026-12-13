-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordDeque.Read.Reader
import Vive.Core.Reference.Library.WordDeque.Init.Reader
import Vive.Core.Reference.Library.WordDeque.Acquire.Binding
import Vive.Core.Reference.Library.WordDeque.Iter.Reader
import Vive.Core.Reference.Library.WordDeque.Pop.Reader
import Vive.Core.Reference.Library.WordDeque.Into.Reader
import Vive.Core.Reference.Library.WordDeque.Swap.Reader
import Vive.Core.Reference.Library.WordDeque.Reserve.Reader
import Vive.Core.Reference.Library.WordDeque.Insert.Reader
import Vive.Core.Reference.Library.WordDeque.Remove.Reader
import Vive.Core.Reference.Library.WordDeque.Rotate.Reader
import Vive.Core.Reference.Library.WordDeque.Contiguous.Reader
import Vive.Core.Reference.Library.WordDeque.Resize.Reader
import Vive.Core.Reference.Library.WordDeque.Drain.Reader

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

private def dequePop (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Pop.Operation.all do
    if let some c := WordDeque.Pop.certify? p proc q then
      let meaning := match q.side with
        | .front => "Returns the first live word and retains the ordered tail. Exhaustion returns Err(0). Keeps the capacity and all memory"
        | .back => "Returns the last live word and retains the prefix. Exhaustion returns Err(0). Keeps the capacity and all memory"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Pop.Operation.valid"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per original word"
      return operation "S-LIBRARY-030" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeInto (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Into.Operation.all do
    if let some c := WordDeque.Into.certify? p proc q then
      let meaning := match q with
        | .construct => "Transfers the entire ring to the consuming iterator and vacates the source, preserving memory"
        | .len => "Returns the number of words remaining in the consuming iterator, preserving the owner and memory"
        | .discard => "Consumes all remaining words and releases the backing capacity. Returns Ok(0)"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Into.disposed_word"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per original word"
      return operation "S-LIBRARY-030" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeSwap (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Swap.Operation.all do
    if let some c := WordDeque.Swap.certify? p proc q then
      let meaning := match q with
        | .swap => "Exchanges exactly two logical words. Valid equal indices succeed unchanged and invalid indices refuse before mutation"
        | .remove .front => "Returns the target word and removes it by swapping with the front before advancing the head"
        | .remove .back => "Returns the target word and removes it by swapping with the back before shortening the ring"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Swap.Operation.valid"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per word"
      return operation "S-LIBRARY-040/041" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeReserve (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Reserve.Operation.all do
    if let some c := WordDeque.Reserve.certify? p proc q then
      let meaning := match q with
        | .reserve => "Makes room beyond the live length via saturated doubling, preserving the logical sequence even when the selected physical transfer overlaps. Refusal preserves the original ring"
        | .exact => "Reserves exactly the required capacity if growth is needed. Preserves all words and refuses a requirement beyond 2^63 before allocation"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Reserve.preserves"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per word"
      return operation "S-LIBRARY-038" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeInsert (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Insert.Operation.all do
    if let some c := WordDeque.Insert.certify? p proc q then
      let meaning := match q with
        | .push .front => "Adds the word at the front in circular order, preserving the original owner on refused growth"
        | .push .back => "Adds the word at the back in circular order, preserving the original owner on refused growth"
        | .insert => "Validates the index before growing. Shifts the shorter side and inserts the word in order. Refusal preserves the owner and scalar snapshots"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Insert.Operation.added"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per position on the shorter side"
      return operation "S-LIBRARY-030/040" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeRemove (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordDeque.Remove.certify? p proc
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordDeque.Remove.removed"]
    ["Returns the indexed word and moves the vacancy to the closer end, preserving logical order, capacity, input index and memory",
     "An invalid index returns Err(0) with the original owner"] dequeAssumptions
  let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per word on the shorter side"
  return operation "S-LIBRARY-040" "deque.remove" (withField spec "referenceInstructionBound" (encode cost))

private def dequeRotate (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Rotate.Operation.all do
    if let some c := WordDeque.Rotate.certify? p proc q then
      let meaning := match q with
        | .left => "Rotates left by the given count, preserving the owner on invalid counts and all physical slots of a full ring"
        | .right => "Rotates right by the given count, preserving the owner on invalid counts and all physical slots of a full ring"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Rotate.Operation.properties"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per position on the shorter side of a sparse ring"
      return operation "S-LIBRARY-041" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeContiguous (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordDeque.Contiguous.certify? p proc
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordDeque.Contiguous.contiguous"]
    ["Places every logical word in order in a contiguous physical run at the resulting head, preserving capacity and allocator state"] dequeAssumptions
  let cost := s!"{c.worker.cost.fixed}"
  return operation "S-LIBRARY-041" "deque.make_contiguous" (withField spec "referenceInstructionBound" (encode cost))

private def dequeResize (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Resize.Operation.all do
    if let some c := WordDeque.Resize.certify? p proc q then
      let meaning := match q with
        | .truncate => "Keeps the requested prefix at the original head and capacity"
        | .clear => "Disposes of the resident words and resets the head to zero at the original capacity"
        | .resize => "Retains the prefix and fills the requested growth with the supplied word. Refused reservation preserves the original owner and live capacity"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Resize.Operation.properties"] [meaning] dequeAssumptions
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per removed or appended word"
      return operation (if q = .resize then "VC-007" else "S-LIBRARY-041") ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def dequeDrain (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Drain.Operation.all do
    if let some c := WordDeque.Drain.certify? p proc q then
      let meaning := match q with
        | .create => "Validates both range endpoints. Success transfers the backing to a drain over that interval and refusal returns the original deque"
        | .len => "Returns the unread interval length of the drain"
        | .next .front => "Takes the first unread word and advances the front. On exhaustion returns empty with the original drain"
        | .next .back => "Takes the last unread word and retreats the back. On exhaustion returns empty with the original drain"
        | .finishEmpty => "Returns the ordered survivors on the original capacity when exhausted. Returns the original drain when words remain"
        | .release => "Settles unread words and releases the entire backing, including unselected survivors"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordDeque.Drain.Cursor.Valid.result",
        "Vive.Core.Reference.Library.WordDeque.Drain.release_word"] [meaning] (if q = .create then dequeAssumptions else dequeAssumptions ++
          ["The selected interval lies within the original ring and contains the unread interval. Only the visited positions are vacant within the original live run"])
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per unread or moved word"
      return operation "S-LIBRARY-030" ("deque." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

def deque? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.named "Deque" [.word])) => dequeRead p proc <|> dequeAcquire p proc <|> dequeIter p proc
  | some (Ty.named "Deque" [.word]) => dequeRead p proc <|> dequePop p proc <|> dequeInto p proc <|> dequeSwap p proc <|> dequeReserve p proc <|> dequeInsert p proc <|> dequeRemove p proc <|> dequeRotate p proc <|> dequeContiguous p proc <|> dequeResize p proc <|> dequeDrain p proc
  | some (Ty.named "DequeDrain" [.word]) | some (Ty.ref (Ty.named "DequeDrain" [.word])) => dequeDrain p proc
  | some (Ty.named "DequeIntoIter" [.word]) => dequePop p proc <|> dequeInto p proc
  | some Ty.word => dequeInit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
