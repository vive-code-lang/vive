-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Decision.Key
import Vive.Core.Reference.Library.Collection.Decision.Protocol

/-! Contracts for a search whose caller supplies the ordering
    or partition predicate after each borrowed probe. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Decision
open Reference.Library.Collection.Decision
private def own {I : Type} (name input behavior refusal : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q)) :=
  rule ("Collection.Decision."++name) input behavior refusal
    "preserves the source and memory, transferring the current role on success" "constant" spec reader
private def window := "a bounded search interval in the original slice"
private def pending := "a pending midpoint in the original slice and a word reply"
def start := own "Scan.opened" "a slice with representable length" "starts at the entire slice, with the match bit clear" "total"
  Scan.opened begin?
def probe := own "Scan.probe" window "loans the resident at the midpoint and yields a pending decision"
  "completed search retains the settled role" Scan.probe probe?
def answer (part : Bool) := own "Reply.spec" pending
  (if part then "selects the next interval from a nonzero predicate reply" else "narrows the interval or records the final comparison")
  (if part then "total" else "codes greater than 2 retain the pending decision for correction")
  (answered part) (answer? part)
def result_ := own "Scan.result" window "returns the final position and match bit"
  "unfinished search retains the settled role" Scan.result result?
def registry (rs : List Record) : Registry
  | "slice_binary_search_by",[_] => some start
  | "slice_search_probe",[_] => some probe
  | "slice_search_answer",[_] => some (answer false)
  | "slice_partition_answer",[_] => some (answer true)
  | "slice_search_result",[_] => some result_
  | "slice_search_key_answer",[_,t] => some (Authored.Decision.Key.rule rs t)
  | _,_ => none
end Catalog.Decision

end ViveProofs.Libraries.Authored
