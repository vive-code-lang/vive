-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Projection
import ViveProofs.Libraries.Authored.DequeTransfer.Append
import ViveProofs.Libraries.Authored.DequeTransfer.Split
import ViveProofs.Libraries.Authored.DequeTransfer.Drop
import ViveProofs.Libraries.Authored.DequeTransfer.Shrink
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.WordDeque.Init.Reader
import Vive.Core.Reference.Library.WordDeque.Reserve.Reader
import Vive.Core.Reference.Library.WordDeque.Endpoint
import Vive.Core.Reference.Library.WordDeque.Runs.Reader
import Vive.Core.Reference.Library.WordDeque.Iter.Reader
import Vive.Core.Reference.Library.WordDeque.Acquire.Reader
import Vive.Core.Reference.Library.WordDeque.Rotate.Reader
import Vive.Core.Reference.Library.WordDeque.Pop.Reader
import Vive.Core.Reference.Library.WordDeque.Into.Reader
import Vive.Core.Reference.Library.WordDeque.Insert.Reader
import Vive.Core.Reference.Library.WordDeque.Remove.Reader
import Vive.Core.Reference.Library.WordDeque.Swap.Reader
import Vive.Core.Reference.Library.WordDeque.Contiguous.Reader
import Vive.Core.Reference.Library.WordDeque.Resize.Reader
import Vive.Core.Reference.Library.WordDeque.Drain.Reader

/-! Core deque operations and their borrowed and owning cursors. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Deque
open WordDeque

private def ring := "A valid word ring with capacity at most 2^63 and a valid head"
private def residents := "A valid ring of arbitrary residents with capacity at most 2^63"
private def cursor := "A valid drain of arbitrary residents with an unread interval inside the selected window"
private def always := "Always succeeds"
private def bad := "Refuses an invalid index, retaining the ring"
private def exhausted := "Refuses when empty, retaining the receiver"
private def readOnly := "Retains inputs and memory"
private def local_ := "Preserves capacity and memory"
private def cost := "shorter side of the split"
private def alloc := "Refuses an unrepresentable capacity or denied allocation"
private def account := "Retains the items in order, tracking exact allocation effects"
private def dispose := "Consumes the owner, releasing its capacity"
private def model (name success refusal frame : String) (unit := "constant") (input := ring) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordDeque."++name,input,success,refusal,frame,unit⟩

def init := project (model "Init.Request.spec" "Creates an empty ring at the least legal capacity covering the request"
  alloc "Retains the capacity argument and tracks any allocation request" (input:="Any capacity word"))
  (packed [none,some 0] 1) Init.Request.spec Init.cases_
def reserve (q : Reserve.Operation) (mode : String) : Rule :=
  ⟨model "Reserve.Operation.spec" ("Reserves the additional room with "++mode++" growth") alloc account (input:=residents),
    _,.counted,q.spec (α:=Reference.Value) true,fun p proc => Reserve.worker? p proc q Reference.Value⟩
def append := rule "ViveProofs.Libraries.Authored.DequeTransfer.Append.spec"
  "Two valid rings of arbitrary residents with independently wrapped allocations"
  "Concatenates the sequences, retaining the emptied donor's head and capacity"
  "An unrepresentable length or allocation denial preserves both rings"
  "Accounts for receiver growth before moving any resident" "donor length"
  DequeTransfer.Append.spec DequeTransfer.Append.read?
def splitOff := rule "ViveProofs.Libraries.Authored.DequeTransfer.Split.spec" residents
  "Keeps the prefix in place and returns the suffix in a fresh ring"
  "An invalid position or allocation denial retains the entire ring"
  "Accounts for the suffix allocation and preserves the split index" "suffix length"
  DequeTransfer.Split.spec DequeTransfer.Split.read?
def metric (capacity : Bool) := rule "ViveProofs.Libraries.Authored.DequeTransfer.Metric.spec"
  residents (if capacity then "Returns the backing capacity" else "Returns the live length")
  always readOnly "constant" (DequeTransfer.Metric.spec capacity) (DequeTransfer.Metric.read? capacity)
def drop := rule "ViveProofs.Libraries.Authored.DequeTransfer.Drop.spec" residents
  "Disposes of every resident in descending physical slot order" always dispose "constant"
  DequeTransfer.Drop.spec DequeTransfer.Drop.read?
def releaseEmpty := rule "ViveProofs.Libraries.Authored.DequeTransfer.Empty.spec" residents
  "Releases an empty backing" "A nonempty ring retains its residents, head and memory"
  dispose "constant" DequeTransfer.Empty.spec DequeTransfer.Empty.read?
def shrink (fit : Bool) : Rule :=
  let make := rule (I:=Request Reference.Value)
    ("ViveProofs.Libraries.Authored.DequeTransfer.Shrink." ++ if fit then "fitSpec" else "spec")
    residents ("Keeps the ring if capacity is zero or if the target exceeds half the capacity. " ++
      "Otherwise rounds " ++ (if fit then "the live length" else "the larger of the live length and minimum") ++
      " up to zero or a power of two")
    "A refused allocation preserves the whole ring and charges one attempt"
    "Transfers every resident in order before releasing the old backing" "live length"
  if fit then make DequeTransfer.Shrink.fitSpec DequeTransfer.Shrink.Fit.read?
  else make DequeTransfer.Shrink.spec DequeTransfer.Shrink.read?
def read (q : Read.Query) (result : String) (layout : Layout) :=
  project (model "Read.Query.spec" result (if q=.get then bad else always) (if q=.release then dispose else readOnly))
    layout q.spec (fun p => Read.cases_ p q)
def endpoint (s : Side) : Rule :=
  ⟨model "Endpoint.observed" ("Returns a loan of the "++s.name++" resident") exhausted readOnly (input:=residents),
    _,.counted,Endpoint.observed s,fun p => (Endpoint.paths p s).certify?⟩
def isEmpty : Rule :=
  ⟨model "Endpoint.isEmpty" "Returns 1 iff the ring is empty" always readOnly (input:=residents),
    _,.counted,Endpoint.isEmpty,fun p => (Endpoint.emptyPaths p).certify?⟩
def runs : Rule :=
  ⟨model "Runs.spec" "Returns two disjoint contiguous runs whose concatenation is the logical sequence" always readOnly (input:=residents),
    _,.counted,Runs.spec (α:=Reference.Value),fun p => (Runs.Open.paths p).certify?⟩
private def piece := "A contiguous window of a valid ring of arbitrary residents"
def runLen : Rule :=
  ⟨model "Runs.Input.length" "Returns the length of the run" always readOnly (input:=piece),
    _,.counted,Runs.Input.length (α:=Reference.Value),fun p => (Runs.Read.lengths p).certify?⟩
def runGet : Rule :=
  ⟨model "Runs.Input.get" "Returns a loan of the indexed logical item of the run"
    "Refuses an out-of-range index within the run" readOnly (input:=piece),
    _,.counted,Runs.Input.get (α:=Reference.Value),fun p => (Runs.Read.paths p).certify?⟩

def push (q : Insert.Operation) (n : Nat) (where_ : String) :=
  project (model "Insert.Operation.spec" ("Inserts the supplied item "++where_) (alloc++" or an invalid insertion point")
    "Consumes the item on success. Failed insertion retains the item and ring, with exact request effects" cost residents)
    (scalar n false [n-1]) (q.spec (α:=Reference.Value)) (fun p => Insert.cases_ p q)
def pop (q : Pop.Operation) : Rule :=
  ⟨model "Pop.Operation.spec" ("Removes and returns the "++q.side.name++" item") exhausted local_
    (input:=if q.kind=.deque then residents else "An iterator owning a valid ring of arbitrary residents"),
    _,.counted,q.spec (α:=Reference.Value) true,fun p proc => Pop.raw? p proc q Reference.Value⟩
def remove := project (model "Remove.spec" "Removes and returns the indexed item, preserving the order of the others"
  bad local_ cost residents) (scalar 2 true) (Remove.spec (α:=Reference.Value)) Remove.cases_
def swap (q : Swap.Operation) (success : String) :=
  project (model "Swap.Operation.spec" success bad local_ (input:=residents)) (if q=.swap then scalar 3 else scalar 2 true)
    (q.spec (α:=Reference.Value)) (fun p => Swap.cases_ p q)
def rotate (q : Rotate.Operation) (direction : String) :=
  project (model "Rotate.Operation.spec" ("Rotates the logical sequence "++direction++" by the count")
    "Refuses a count larger than the length" local_ "positions moved in a partially filled ring" residents)
    (scalar 2) (q.spec (α:=Reference.Value)) (fun p => Rotate.Public.cases_ p q)
def contiguous := project (model "Contiguous.spec" "Moves the complete sequence into one contiguous run" always local_ (input:=residents))
  (scalar 1) (Contiguous.spec (α:=Reference.Value)) Contiguous.paths
def resize (k : Resize.Kind) (success : String) (α : Type := Reference.Value) [Resident α] : Rule :=
  ⟨model "Resize.Kind.raw" success (if k=.cut then always else alloc)
    "Tracks reservation and releases deleted items in logical order" "items inserted or removed"
    (if (Resident.scalar? (α:=α)).isSome then ring else residents),
    _,.counted,k.raw (α:=α),fun p proc => Resize.raw? p proc k α⟩
def clear := project (model "Resize.Operation.spec" "Releases all items in order and resets the head" always
    "Preserves capacity" "input length" residents)
  (scalar 1) (Resize.Operation.clear.spec (α:=Reference.Value)) (fun p => Resize.Public.paths p .clear)

def acquire (q : Acquire.Operation) : Rule :=
  ⟨model "Acquire.Operation.spec" (if q=.iter then "Borrows the whole sequence" else "Borrows the requested half-open interval")
    (if q=.iter then always else "Refuses reversed or out-of-range endpoints") readOnly (input:=residents),
    _,.counted,q.spec (α:=Reference.Value) true,fun p proc => Acquire.raw? p proc q Reference.Value⟩
def iter (q : Iter.Operation) (success : String) :=
  project (model "Iter.Operation.spec" success (if q=.len then always else exhausted)
    "Retains the underlying ring and memory, returning the precise remaining window"
    (input:="A valid ring of arbitrary residents and its anchored window"))
    (if q=.len then scalar 2 true else borrow 2) (q.spec (α:=Reference.Value)) (fun p => Iter.cases_ p q)
def into (q : Into.Operation) (result frame : String) (layout : Layout) :=
  project (model "Into.Operation.spec" result always frame "live items"
    (if q=.construct then residents else "An iterator owning a valid ring of arbitrary residents"))
    layout (q.spec (α:=Reference.Value)) (fun p => Into.cases_ p q)
def remaining : Layout :=
  ⟨[.input 0,.vacant],.original,[.vacant,(Layout.Place.output 0).field 0],[]⟩
def intoLen : Layout :=
  ⟨[(Layout.Place.input 0).loan,.vacant],.original,[(Layout.Place.output 0).loan,.output 2],[]⟩

def drainLayout : Layout := {packed [some 0,some 1,some 2,none] 3 with
  refusal := [(Layout.Place.output 3).field 1,.output 1,.output 2,.vacant]}
def drain := project (model "Drain.start" "Creates a drain over the selected half-open interval"
  "Refuses reversed or out-of-range endpoints, returning the original ring" "Transfers the ring on success, with memory retained" (input:=residents))
  drainLayout (Drain.start (α:=Reference.Value)) Drain.Open.paths
def drainLen := project (model "Drain.length" "Returns the number of remaining selected items" always readOnly (input:=cursor))
  (scalar 1 true) (Drain.length (α:=Reference.Value)) Drain.Read.lenPaths
def drainNext (s : Side) : Rule :=
  ⟨model "Drain.advanceRaw" ("Returns the "++s.name++" unread resident, advancing that endpoint") exhausted local_ (input:=cursor),
    _,.counted,Drain.advanceRaw (α:=Reference.Value) s,fun p proc => Drain.Read.next? p proc s true⟩
def finish : Rule :=
  ⟨model "Drain.Close.spec" "Closes the gap and returns the ring with the entire selected interval removed"
    "Refuses a drain with live items, retaining the drain" "Transfers custody of the ring. Preserves capacity and memory" cost cursor,
    _,.counted,Drain.Close.spec (α:=Reference.Value),Drain.Close.raw?⟩
def closeAll : Rule :=
  ⟨model "Drain.Dispose.closeAll" "Releases unread items from the front and returns the ordered survivors"
    always "Preserves capacity and accounts for each release"
    "remaining items and shorter side of the gap" cursor,_,.counted,Drain.Dispose.closeAll (α:=Reference.Value),Drain.Dispose.closeAll?⟩
def discard := project (model "Drain.discard" "Consumes remaining items, closes the gap and drops the ring" always dispose
  "remaining items and shorter side of the gap" cursor) (scalar 1) (Drain.discard (α:=Reference.Value)) Drain.Dispose.releasePaths

def base : String → Option Rule
  | "deque_len" => some (read .len "Returns the length" (scalar 1 true))
  | "deque_capacity" => some (read .capacity "Returns the capacity" (scalar 1 true))
  | "deque_get" => some (read .get "Returns a shared reference to the indexed word" (borrow 2))
  | "deque_runs" => some runs
  | "deque_drop" => some (read .release "Disposes the ring" (scalar 1))
  | _ => none

def get : Registry
  | "deque_drain",[_] => some drain
  | "deque_drain_len",[_] => some drainLen
  | "deque_drain_next",[_] => some (drainNext .front)
  | "deque_drain_next_back",[_] => some (drainNext .back)
  | "deque_drain_finish_empty",[_] => some finish
  | "deque_drain_close",[_] => some closeAll
  | "deque_drain_discard",[_] => some discard
  | "deque_make_contiguous",[_] => some contiguous
  | "deque_rotate_left",[_] => some (rotate .left "left")
  | "deque_rotate_right",[_] => some (rotate .right "right")
  | "deque_swap",[_] => some (swap .swap "Exchanges the two indexed items")
  | "deque_swap_remove_front",[_] => some (swap (.remove .front) "Exchanges the indexed item with the front, then removes and returns it")
  | "deque_swap_remove_back",[_] => some (swap (.remove .back) "Exchanges the indexed item with the back, then removes and returns it")
  | "deque_front",[_] => some (endpoint .front)
  | "deque_back",[_] => some (endpoint .back)
  | "deque_run_len",[_] => some runLen
  | "deque_run_get",[_] => some runGet
  | "deque_iter",[_] => some (acquire .iter)
  | "deque_range",[_] => some (acquire .range)
  | "deque_iter_len",[_] => some (iter .len "Returns the window length")
  | "deque_iter_next",[_] => some (iter .next "Borrows the first remaining resident and advances the front")
  | "deque_iter_next_back",[_] => some (iter .back "Borrows the last remaining resident and retreats the back")
  | "deque_append",[_] => some append
  | "deque_split_off",[_] => some splitOff
  | "deque_shrink_to",[_] => some (shrink false)
  | "deque_shrink_to_fit",[_] => some (shrink true)
  | "deque_release_empty",[_] => some releaseEmpty
  | "deque_is_empty",[_] => some isEmpty
  | "deque_truncate",[_] => some (resize .cut "Keeps at most the requested prefix")
  | "deque_clear",[_] => some clear
  | "deque_resize_copy",[ty] =>
    let result := "Truncates to the requested length or extends with the supplied value"
    some (if ty == .word then resize .resize result UInt64 else resize .resize result)
  | "deque_init",[_] => some init
  | "deque_push_front",[_] => some (push (.push .front) 2 "at the front")
  | "deque_push_back",[_] => some (push (.push .back) 2 "at the back")
  | "deque_insert",[_] => some (push .insert 3 "at the requested position")
  | "deque_remove",[_] => some remove
  | "deque_pop_front",[_] => some (pop ⟨.deque,.front⟩)
  | "deque_pop_back",[_] => some (pop ⟨.deque,.back⟩)
  | "deque_into_iter",[_] => some (into .construct "Returns an owning iterator" "Transfers the ring to the iterator" (packed [some 0,none] 1))
  | "deque_into_len",[_] => some (into .len "Returns the number of remaining items" readOnly intoLen)
  | "deque_into_remaining",[_] => some (into .len "Returns the remaining ring" "Transfers the ring from the iterator, retaining memory" remaining)
  | "deque_into_discard",[_] => some (into .discard "Disposes the remaining residents in logical order" dispose (scalar 1))
  | "deque_into_next",[_] => some (pop ⟨.iter,.front⟩)
  | "deque_into_next_back",[_] => some (pop ⟨.iter,.back⟩)
  | "deque_reserve",[_] => some (reserve .reserve "geometric")
  | "deque_reserve_exact",[_] => some (reserve .exact "exact")
  | name,[.word] => base name
  | "deque_len",[_] => some (metric false)
  | "deque_capacity",[_] => some (metric true)
  | "deque_drop",[_] => some drop
  | _,_ => none

end Deque
end Catalog

end ViveProofs.Libraries.Authored
