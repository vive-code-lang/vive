-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Core.Reference.Library.Collection.Producer.Steps
import Vive.Core.Reference.Library.Collection.Producer.Vector
import Vive.Core.Reference.Library.Collection.Producer.Seeded

/-! Exact custody of the partially populated vector and any unspent seed. -/
namespace ViveProofs.Libraries.Authored.Catalog.Producers
open Vive.Core Reference Reference.Library Collection
open Windows (mathematical)

private def opening? (seeded : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (Producer.Dense.spec seeded) p q) :=
  match seeded with
  | false => Producer.Dense.open? p q
  | true => Producer.Opening.seeded? Producer.Dense.opening Producer.Dense.open? p q

def start (seeded : Bool) :=
  rule ("Vive.Core.Reference.Library.Collection.Producer.Dense.spec " ++ toString seeded)
    "a vector with length ≤ capacity < 2^64, a target length and any supplied seed"
    "truncates the suffix or reserves for the entire target before publishing the pending vector and quota"
    "denied growth leaves the original vector and any seed in place"
    "retains the target and tracks every allocation attempt and suffix release"
    "discarded residents" (Producer.Dense.spec seeded) (opening? seeded)

private def pending := "a partial collection, its word quota and any unspent seed"
private def intact := "preserves the residents in order and the entire memory"
def finish :=
  mathematical Producer.finish "Producer.finishWith false" pending
    "consumes the pending state and returns the partial collection" "always succeeds" intact
    id (Producer.finishWith false) Producer.finish_exact
def cancel :=
  mathematical Producer.cancel "Producer.finishWith true" pending
    "consumes the pending state and returns the partial collection and seed" "always succeeds" intact
    id (Producer.finishWith true) Producer.cancel_exact
def borrow :=
  mathematical Producer.borrow "Producer.seedLoan" pending
    "lends the seed when at least two destinations remain"
    "a quota of zero or one leaves the result vacant" "preserves the shared state and memory"
    id Producer.seedLoan Producer.borrow_exact

private def vector := "a pending vector with a word quota and arbitrary residents"
def put (seeded : Bool) :=
  mathematical (Producer.put seeded) ("Producer.offer " ++ toString seeded) vector
    "moves the offered resident into the vector and reports the decremented quota"
    (if seeded then "a full buffer or quota below two returns the offered resident"
     else "a full buffer or zero quota returns the offered resident")
    "retains all previous residents, any seed, the capacity and memory"
    id (Producer.offer seeded) (Producer.put_exact seeded)
def last :=
  mathematical Producer.last "Producer.takeLast" vector
    "moves the seed into the last position, returning the completed vector"
    "a full buffer or quota other than one retains the seeded state" intact
    id Producer.takeLast Producer.last_exact

def registry : Registry
  | "vector_resize_with",[_] => some (start false)
  | "vector_resize",[_] => some (start true)
  | "vector_resize_put",[_] => some (put false)
  | "vector_resize_clone_put",[_] => some (put true)
  | "vector_resize_last",[_] => some last
  | "vector_resize_finish",[_] | "deque_resize_finish",[_] => some finish
  | "resize_clone_seed",[_,_] => some borrow
  | "resize_clone_cancel",[_,_] => some cancel
  | _,_ => none
end ViveProofs.Libraries.Authored.Catalog.Producers
