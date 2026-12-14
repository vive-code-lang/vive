-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Collection.Ring.Put

/-! Shared views, entry edits and mutable traversal of a sparse ring. -/
namespace Vive.Core.Reference.Library.Collection.Ring.Methods
open Adapter.Raw

private def op (name input success refusal : String) (spec : I → Adapter.Call)
    (reader : ∀ p q, Option (Adapter.Implementation spec p q)) :=
  rule ("Vive.Core.Reference.Library.Collection.Ring."++name) input success refusal
    "Preserves the ring's head, capacity and Reference memory" "constant" spec reader

private def domain := "A valid ring of arbitrary residents with capacity at most 2^63"
private def roleInput : Kind → String
  | .entry => domain
  | .iter => domain ++ " and a remaining half-open interval within the ring"
  | .pair => domain ++ " and the lengths of its runs on either side of the wrap"
private def full := "Always succeeds"

def shared := op "Request.shared" domain
  "Borrows two contiguous runs whose concatenation is the logical sequence" full Request.shared shared?
def read := op "Request.lookup" domain
  "Borrows the indexed resident" "Refuses an invalid index, retaining the ring" Request.lookup lookup?
def start (range_ : Bool) := op "Request.start" domain
  (if range_ then "Acquires the requested half-open interval" else "Acquires the full logical sequence")
  (if range_ then "Refuses invalid endpoints, retaining the deque" else full) (opened range_) (open? range_)
def both := op "Request.pair" domain "Acquires two contiguous runs split at the physical wrap" full Request.pair runs?
def measure (pair : Bool) := op "Request.size" (roleInput (if pair then .pair else .iter))
  (if pair then "Returns both run lengths" else "Returns the remaining iterator length") full (size pair) (size? pair)
def pick (q : Query) :=
  let which := match q with
    | .index => "the indexed resident"
    | .iter back => if back then "the last remaining resident" else "the first remaining resident"
    | .run second => "the indexed resident of the " ++ (if second then "second" else "first") ++ " run"
  op "Request.spec" (roleInput q.kind)
    ("Transfers "++which++" and issues a ticket for its vacant slot")
    "An invalid index or exhaustion retains the entire receiver" (find q) (find? q)
def put (k : Kind) := op "Request.put" "A ticket with an acquired vacancy and a replacement resident"
  "Fills the selected slot and restores the deque or traversal cursor" full (store k) (put? k)
def close := op "Request.close" domain "Recovers the current deque" full Request.close close?

def registry : Registry
  | "deque_runs",[_] => some shared
  | "deque_get",[_] => some read
  | "deque_open",[_] => some (pick .index)
  | "deque_close",[_] => some (put .entry)
  | "deque_range_mut",[_] => some (start true)
  | "deque_iter_mut",[_] => some (start false)
  | "deque_iter_mut_len",[_] => some (measure false)
  | "deque_iter_mut_next",[_] => some (pick (.iter false))
  | "deque_iter_mut_next_back",[_] => some (pick (.iter true))
  | "deque_iter_mut_put",[_] => some (put .iter)
  | "deque_iter_mut_close",[_] | "deque_mut_slices_close",[_] => some close
  | "deque_as_mut_slices",[_] => some both
  | "deque_mut_slices_lengths",[_] => some (measure true)
  | "deque_mut_first_open",[_] => some (pick (.run false))
  | "deque_mut_second_open",[_] => some (pick (.run true))
  | "deque_mut_slices_put",[_] => some (put .pair)
  | _,_ => none
end Vive.Core.Reference.Library.Collection.Ring.Methods
