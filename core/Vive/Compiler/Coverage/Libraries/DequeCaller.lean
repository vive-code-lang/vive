-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Collection.Ring.Member.Reader
import Vive.Core.Reference.Library.Collection.Ring.Methods
import Vive.Core.Reference.Library.WordDeque.Methods
import Vive.Core.Reference.Library.WordDeque.Acquire.Binding

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def anchor : String → String
  | "deque_iter" | "deque_range" | "deque_iter_len" | "deque_iter_next" | "deque_iter_next_back"
  | "deque_runs" | "deque_run_len" | "deque_run_get" => "S-LOAN-003"
  | "deque_reserve" | "deque_reserve_exact" | "deque_shrink_to" | "deque_shrink_to_fit" => "S-LIBRARY-038"
  | "deque_insert" | "deque_remove" | "deque_swap_remove_front" | "deque_swap_remove_back" => "S-LIBRARY-040"
  | "deque_rotate_left" | "deque_rotate_right" | "deque_swap" | "deque_make_contiguous"
  | "deque_clear" | "deque_truncate" => "S-LIBRARY-041"
  | "deque_resize_copy" => "VC-007"
  | _ => "S-LIBRARY-030"

/-- Imported receivers keep their full nominal identity. The selected
    instance proposes a method. Its reader must prove the caller itself. -/
def dequeCaller? (p : Checked) (proc : CheckedProc) (name : String) (types : List Ty) :
    Option JsonOutput.Value := do
  let select := WordDeque.Methods.select (some (p,proc.decl))
  let some method := select false name types <|>
    Collection.Ring.Methods.registry name types <|>
    Collection.Ring.Member.select proc.decl name types | none
  let result ← method? p proc method <|> do
    -- A direct item transfer works for any resident. Copying a word
    -- into a separate reply slot may require the word model.
    guard (types == [.word] && proc.decl.args.length == 3)
    let some words := select true name types | none
    method? p proc words
  return operation (anchor name) (name.replace "deque_" "deque.") result

private def dequeAssumptions :=
  ["A ring with length ≤ capacity ≤ 2^63 and head < capacity (head = 0 at zero capacity). Its sparse backing contains exactly its logical words in circular order",
   "Word scalar inputs and fresh outputs"]

private def dequeInit (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordDeque.Init.certify? p proc
  let tag := if c.form == .optional then ". Tag 1 carries the new owner and tag 0 has no payload" else ""
  let spec := proved [executionTheorem,
    "Vive.Core.Reference.Library.WordDeque.Init.Request.success",
    "Vive.Core.Reference.Library.WordDeque.Init.Request.oversize"]
    ["Returns an empty deque with the least sufficient initial capacity, zero or a power of two through 2^63" ++ tag,
     "An oversized request refuses before allocation. The policy determines every other allocation outcome and the exact final memory"]
    ["A word capacity and a fresh result slot"]
  return operation "S-LIBRARY-030" "deque.init" (withField spec "referenceInstructionBound" (encode c.worker.cost.fixed))

private def dequeAcquire (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordDeque.Acquire.Operation.all do
    if let some c := WordDeque.Acquire.certify? p proc q then
      if q = .iter then
        let spec := proved [executionTheorem,"Vive.Core.Reference.Library.WordDeque.Ring.Valid.indexed"]
          ["Returns the number of live elements, preserving the exact view and memory"] dequeAssumptions
        return operation "S-LIBRARY-030" "deque.len" (withField spec "referenceInstructionBound" (encode c.observer.cost.fixed))
      let error := if c.layout.isSome then "Err(0)" else "refuses invalid endpoints"
      let spec := proved ["Vive.Core.Reference.Library.WordDeque.Acquire.Certificate.entered",
        "Vive.Core.Reference.Library.WordDeque.Acquire.carries",
        executionTheorem]
        ["The selected producer publishes the exact half-open iterator window at the match-arm entry. Invalid endpoints leave the role slot vacant",
         s!"The scoped observer returns the requested window length or {error}, preserving the parent view, scalar snapshots and memory"]
        dequeAssumptions
      return operation "S-LOAN-003" ("deque." ++ q.name)
        (withField spec "referenceInstructionBound" (encode c.observer.cost.fixed))
  none

/-- A tagged word reply can implement a deque operation without a
    named SDK call. Its receiver and argument count narrow the search.
    Each candidate must prove the same complete method as an import. -/
def deque? (p : Checked) (proc : CheckedProc) : Option Value :=
  let pick (names : List String) := names.findSome? fun n => dequeCaller? p proc ("deque_" ++ n) [.word]
  let arity := proc.decl.args.length
  match (proc.decl.args.head?.map (·.ty) : Option Ty) with
  | some (.ref (.named "Deque" [.word])) =>
    match arity with
    | 3 => pick ["len","capacity"] <|> dequeAcquire p proc
    | 4 => pick ["get","iter_len","iter_next","iter_next_back"] <|> dequeAcquire p proc
    | _ => dequeAcquire p proc
  | some (.named "Deque" [.word]) =>
    match arity with
    | 2 => pick ["into_iter"]
    | 3 => pick ["drop","pop_front","pop_back","make_contiguous","clear"]
    | 4 => pick ["swap_remove_front","swap_remove_back","reserve","reserve_exact","push_front",
        "push_back","remove","rotate_left","rotate_right","truncate","drain"]
    | 5 => pick ["swap","insert","resize_copy"]
    | _ => none
  | some (.named "DequeDrain" [.word]) => pick ["drain_next","drain_next_back","drain_finish_empty","drain_discard"]
  | some (.ref (.named "DequeDrain" [.word])) => pick ["drain_len"]
  | some (.named "DequeIntoIter" [.word]) => pick ["into_next","into_next_back","into_len","into_discard"]
  | some (.ref (.named _ [.word])) => dequeAcquire p proc
  | some .word => dequeInit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
