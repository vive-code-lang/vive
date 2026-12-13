-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Collection.Ring.Put

/-! Mutable deque cursors acquire and refill the same
    physical bucket holding each requested logical item. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.MutableRing
open Reference.Library.Collection.Ring
private def op {I : Type} (name domain success refusal : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q)) :=
  rule ("Collection.Ring."++name) domain success refusal
    "retains the head, capacity and memory, transferring the complete resident through its selected bucket"
    "constant" spec reader
private def domain := "a fully occupied logical interval of a sparse circular backing, capacity at most 2^63"
private def full := "total"
def start (range_ : Bool) := op "Request.start" domain
  (if range_ then "acquires the half-open logical interval" else "acquires the full logical sequence")
  (if range_ then "invalid endpoints retain the deque" else full) (opened range_) (open? range_)
def both := op "Request.pair" domain "acquires two contiguous runs split at the physical wrap" full Request.pair runs?
def shared := rule "Collection.Ring.Request.shared" domain
  "Returns both physical runs in logical order, splitting at the end of storage" full
  "Retains the shared deque and memory" "constant" Request.shared shared?
def read := rule "Collection.Ring.Request.lookup" domain
  "Lends the original resident at the logical index" "Refuses an out-of-range index"
  "Retains the shared deque, index and memory" "constant" Request.lookup lookup?
def measure (pair : Bool) := op "Request.size" domain
  (if pair then "returns the two run lengths" else "returns the remaining iterator length") full (size pair) (size? pair)
def pick (q : Reference.Library.Collection.Ring.Query) := op "Request.spec" domain
  "transfers the resident at its logical index and issues a visit over its vacant bucket"
  "out of range or exhaustion retains the complete role" (find q) (find? q)
def put (k : Kind) := op "Request.put" "an acquired vacancy and a replacement resident"
  "fills the selected logical slot and restores the deque or traversal role" full (store k) (put? k)
def close := op "Request.close" domain "recovers the current deque" full Request.close close?
def registry : Registry
  | "deque_runs",[_]=>some shared
  | "deque_get",[_]=>some read
  | "deque_open",[_]=>some (pick .index)
  | "deque_close",[_]=>some (put .entry)
  | "deque_range_mut",[_]=>some (start true)
  | "deque_iter_mut",[_]=>some (start false)
  | "deque_iter_mut_len",[_]=>some (measure false)
  | "deque_iter_mut_next",[_]=>some (pick (.iter false))
  | "deque_iter_mut_next_back",[_]=>some (pick (.iter true))
  | "deque_iter_mut_put",[_]=>some (put .iter)
  | "deque_iter_mut_close",[_] | "deque_mut_slices_close",[_]=>some close
  | "deque_as_mut_slices",[_]=>some both
  | "deque_mut_slices_lengths",[_]=>some (measure true)
  | "deque_mut_first_open",[_]=>some (pick (.run false))
  | "deque_mut_second_open",[_]=>some (pick (.run true))
  | "deque_mut_slices_put",[_]=>some (put .pair)
  | _,_=>none
end Catalog.MutableRing

end ViveProofs.Libraries.Authored
