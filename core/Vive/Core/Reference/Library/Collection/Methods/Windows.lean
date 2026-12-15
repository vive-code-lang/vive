-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Collection.Delegate
import Vive.Core.Reference.Library.Collection.Laws.Iterator
import Vive.Core.Reference.Library.Collection.Indexed

/-! Each contract specifies the frame through named inputs, array
    contents, slice positions and an ordered list of release effects. -/
namespace Vive.Core.Reference.Library.Collection.Methods.Windows
open Adapter Adapter.Raw
open Sequence (view buffer)

variable [DecidableEq Instr]

def make (c : Reference.Library.Collection.Contract) (name input result failure frame : String) :=
  rule ("Vive.Core.Reference.Library.Collection."++name) input result failure frame "constant" c.spec c.certify?
/-- Interpret a checked decision tree through an independent model. -/
def mathematical (c : Reference.Library.Collection.Contract) (name input result failure frame : String)
    (encode : I → Reference.Library.Collection.Input) (spec : I → Call) (agrees : ∀ x, c.spec (encode x) = spec x) :=
  rule ("Vive.Core.Reference.Library.Collection."++name) input result failure frame "constant" spec
    (Delegate.lift (c:=c) spec encode agrees)
def sequence (s : Reference.Library.Collection.Source) := if s.kind = .buffer then "A buffer of arbitrary values with representable length" else "A window of arbitrary values with representable length"
private def unchanged := "Preserves the sequence, inputs and memory"
def read (s : Source) (c : Reference.Library.Collection.Contract) (name result failure : String) :=
  make c ("Sequence."++name) (sequence s) result failure unchanged
def bad := "Refuses an out-of-range index"
def empty := "Refuses an empty sequence"
def sub (s : Source) := read s (Sequence.sub s) "sub"
  "Returns the shared half-open interval with both endpoints relative to the source" "Refuses invalid endpoints"
private def source (s : Source) (words : Bool) :=
  if words then "A sequence of words with representable length" else sequence s
def indexed (s : Source) (words : Bool) (c : Collection.Contract) (name result frame : String)
    (spec : Input → Call) (eq : ∀ r,c.spec r = spec r) (ok : Indexed.valid s spec) :=
  rule ("Vive.Core.Reference.Library.Collection.Sequence."++name) (source s words) result bad frame "constant"
    (fun r : Indexed.Request s words => spec r.val)
    (fun p q => (Indexed.paths c s words spec eq ok p).certify? q)
def get (s : Source) (dense : Laws.dense s) :=
  let c := Sequence.atIndex s
  indexed s false c "atIndex" "Borrows the indexed item" unchanged c.spec
    (fun _ => rfl) (Indexed.access s dense _)
def copyAt (s : Source) (dense : Laws.dense s) (words : Bool) :=
  let c := Sequence.copyAt s
  indexed s words c "copyAt" "Copies the indexed item" unchanged c.spec
    (fun _ => rfl) (Indexed.access s dense _)
def tagged (s : Source) (dense : Laws.dense s) (words : Bool) (format : Dense.Edit.Format) :=
  rule "Vive.Core.Reference.Library.Collection.Indexed.tagged" (source s words)
    (if format == .optional then "Returns tag 1 with a copy of the indexed resident"
      else "Returns tag 0 with a copy of the indexed resident")
    (if format == .optional then "Returns tag 0 without a payload for an out-of-range index"
      else "Returns tag 1 with zero for an out-of-range index") unchanged "constant"
    (Indexed.tagged (s:=s) (words:=words) format)
    (Indexed.reply? s dense words format)
def displaced (fresh words : Bool) :=
  rule "Vive.Core.Reference.Library.Collection.Sequence.displaced" (source buffer words)
    (if fresh then "Copies in the item and returns the displaced resident in a fresh result"
     else "Swaps the indexed resident and the live input item") bad
    "Preserves the index, length, capacity, memory and all other residents. Refusal leaves the buffer intact" "constant"
    (fun r : Indexed.Request buffer words => Sequence.displaced r.val (Indexed.incoming words) fresh)
    (fun p q => (Indexed.changes fresh words p).certify? q)
def head := read view (Sequence.first view) "first" "Borrows the first item" empty
def tail := read view (Sequence.last view) "last" "Borrows the last item" empty
def whole (source : Term) := read buffer (Sequence.entire buffer source) "entire"
  "Borrows all initialized elements" "Always succeeds"
def heapRoot := tuple [store buffer]
def peek (owner : Term) := read buffer (Sequence.get buffer [owner.ref] 0) "get"
  "Borrows the resident root" empty
def retainItem :=
  let left := arg "left"
  let scan := tuple [store buffer, bits left, bits (arg "repair")]
  read buffer (Sequence.get buffer [scan.ref] (left-1)) "get"
    "Borrows the last unvisited heap resident" "Refuses when no unvisited resident remains"
def zero := read view (Sequence.isEmpty [store view] (length view)) "isEmpty" "Returns 1 iff the window is empty" "Always succeeds"
def split := read view (Sequence.splitAt view) "splitAt" "Returns the prefix and suffix at the selected position" bad
def front := read view (Sequence.splitFirst view) "splitFirst" "Returns the first loan and the remaining suffix" empty
def back := read view (Sequence.splitLast view) "splitLast" "Returns the last loan and the remaining prefix" empty

def iterator (k : Iterator.Kind) (name : String) : Option Adapter.Raw.Contract :=
  let item := "A sequence of representable length and its anchored interval"
  let query (c : Reference.Library.Collection.Contract) (law res : String) :=
    make c ("Iterator."++law) item res "Always succeeds on a valid interval"
      "Retains the underlying sequence, inputs and memory"
  let take (reverse nth : Bool) :=
    let skip := k.source.kind == .slice
    let spec := if skip then Iterator.skip k reverse nth else Iterator.step k reverse
    let operation := if nth then "nth" else if reverse then "last" else "first"
    let end_ := if reverse then "from the back" else "from the front"
    make spec (if skip then "Iterator.skip" else "Iterator.step") item ("Borrows the "++operation++" remaining item "++end_)
      "Refuses a skip outside the remaining interval and leaves an exhausted iterator"
      "Advances the chosen endpoint past the loan. Retains the underlying sequence and memory"
  match name with
  | "iter" => some (query (Iterator.create k) "create" "Creates the iterator for all initialized items")
  | "iter_len" => some (query (Iterator.size k) "size" "Returns the remaining count")
  | "iter_clone" => some (query (Iterator.clone k) "clone" "Copies the anchored interval")
  | "iter_as_slice" => some (query (Iterator.rest k) "rest" "Returns a shared view of the remaining interval")
  | "iter_next" => some (take false false)
  | "iter_next_back" => some (take true false)
  | "iter_nth" => some (take false true)
  | "iter_nth_back" => some (take true true)
  | _ => none

def method : String → Option Adapter.Raw.Contract
  | "slice_sub" => some (sub view)
  | "slice_get" => some (get view (by trivial))
  | "slice_first" => some head
  | "slice_last" => some tail
  | "slice_is_empty" => some zero
  | "slice_split_at" => some split
  | "slice_split_first" => some front
  | "slice_split_last" => some back
  | "vector_slice" => some (sub buffer)
  | "vector_as_slice" => some (whole (Sequence.root buffer))
  | "vector_get" => some (get buffer (by trivial))
  | "vector_exchange" => some (displaced false false)
  | "heap_as_slice" => some (whole heapRoot.ref)
  | "heap_peek" => some (peek heapRoot)
  | "heap_peek_mut_get" => some (peek (tuple [heapRoot]))
  | "heap_retain_item" => some retainItem
  | name =>
    if name.startsWith "slice_" then iterator Iterator.slice (name.drop 6)
    else if name.startsWith "vector_" then iterator Iterator.vector (name.drop 7)
    else if name.startsWith "heap_" then iterator Iterator.heap (name.drop 5)
    else none
def registry : Registry
  | "vector_copy_at",[t] => some (copyAt buffer (by trivial) (t == .word))
  | "vector_replace",[t] => some (displaced true (t == .word))
  | name,[_] => method name
  | _,_ => none

end Vive.Core.Reference.Library.Collection.Methods.Windows
