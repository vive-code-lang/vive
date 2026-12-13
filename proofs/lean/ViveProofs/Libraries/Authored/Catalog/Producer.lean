-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Core.Reference.Library.Collection.Producer.Steps
import Vive.Core.Reference.Library.Collection.Producer.Vector
import Vive.Core.Reference.Library.Collection.Producer.Seeded
import Vive.Core.Reference.Library.WordDeque.Producer.Open
import Vive.Core.Reference.Library.WordDeque.Producer.Step

/-! Custody of the partially populated sequence and any unspent seed. -/
namespace ViveProofs.Libraries.Authored.Catalog.Producers
open Vive.Core Reference Reference.Library Collection
open Windows (mathematical)

private def start (seeded : Bool) (model domain : String) (opening : I → Producer.Opening)
    (read? : (p : Checked) → (q : CheckedProc) →
      Option (Adapter.Implementation (Producer.Opening.spec opening false) p q)) :=
  rule ("Vive.Core.Reference.Library." ++ model ++ ".spec " ++ toString seeded)
    (domain ++ ", a target length and any supplied seed")
    "truncates the suffix or reserves for the entire target before publishing the pending owner and quota"
    "refused growth leaves the original owner and any seed in place"
    "retains the target and tracks every allocation attempt and suffix release"
    "discarded residents" (Producer.Opening.spec opening seeded)
    (match seeded with
      | false => read?
      | true => Producer.Opening.seeded? opening read?)

def dense (seeded : Bool) := start seeded "Collection.Producer.Dense"
  "a vector with length ≤ capacity < 2^64" Producer.Dense.opening Producer.Dense.open?
def ring (seeded : Bool) := start seeded "WordDeque.Producer"
  "a valid deque with capacity ≤ 2^63" WordDeque.Producer.opening WordDeque.Producer.open?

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

def step (k : WordDeque.Producer.Step) :=
  rule "Vive.Core.Reference.Library.WordDeque.Producer.Step.spec" "a valid pending ring, quota and any seed"
    (match k with
      | .put => "moves the offered item to the back if at least one position remains"
      | .clone => "moves the offered item to the back if at least two positions remain, retaining the seed"
      | .last => "moves the seed to the back if exactly one position remains and returns the completed deque")
    "a wrong quota or refused growth preserves the ring and all offered values"
    "reports the remaining quota on an offer and tracks every allocation attempt"
    "constant" k.spec (fun p => (WordDeque.Producer.Step.paths p k).certify?)

def registry : Registry
  | "vector_resize_with",[_] => some (dense false)
  | "vector_resize",[_] => some (dense true)
  | "vector_resize_put",[_] => some (put false)
  | "vector_resize_clone_put",[_] => some (put true)
  | "vector_resize_last",[_] => some last
  | "deque_resize_with",[_] => some (ring false)
  | "deque_resize",[_] => some (ring true)
  | "deque_resize_put",[_] => some (step .put)
  | "deque_resize_clone_put",[_] => some (step .clone)
  | "deque_resize_last",[_] => some (step .last)
  | "vector_resize_finish",[_] | "deque_resize_finish",[_] => some finish
  | "resize_clone_seed",[_,_] => some borrow
  | "resize_clone_cancel",[_,_] => some cancel
  | _,_ => none
end ViveProofs.Libraries.Authored.Catalog.Producers
