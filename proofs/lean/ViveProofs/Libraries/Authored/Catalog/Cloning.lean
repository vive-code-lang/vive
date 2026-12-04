-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Collection.Cloning.History
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Reader
import Vive.Compiler.Correspondence.Equality

/-! Typed contracts for constructing a vector from borrowed
    originals, lending a succession of source and destination
    pairs, and copying a word slice one or more times. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Cloning
open Reference.Library.Collection.Cloning
private def own {I : Type} (name input result refusal frame : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q))
    (unit := "constant") := rule ("Collection.Cloning."++name) input result refusal frame unit spec reader
private def alloc := "retains the source, charges the exact allocation delta and records the request outcome"
private def pure_ := "retains the source and memory, moving the destination and any passed items through public slots"
private def state := "a shared slice and a slot with its initialized destination, position and target count"
private def pair := "a shared slice and a destination scan with its source position"
private def no := "total"
def create (e : Bool) := own "Opening.Start.spec" "a shared slice of representable length and any existing vector"
  (if e then "reserves room for the whole source, preserving the prefix" else "provides an empty vector with capacity equal to the source length")
  "overflow or allocation denial retains the inputs" alloc (Opening.spec e) (Opening.read? e)
def next := own "Builder.next" state "loans the resident at the current position and issues a slot" "exhaustion retains the scan"
  pure_ Builder.next next?
def put := own "Builder.put" state "appends the supplied resident and advances the slot" "a full destination retains both the slot and item"
  pure_ Builder.put put?
def cancel := own "Builder.cancel" state "restores the scan at its previous position" no pure_ Builder.cancel cancel?
def finish (early : Bool) := own "Builder.close" state "returns the initialized destination"
  (if early then no else "unfinished slots retain the scan") pure_ (close early) (close? early)
def acquire := own "Transfer.Pair.spec" "a shared slice, vector and interval endpoints" "opens a destination interval matching the source length"
  "invalid endpoints or unequal lengths retain the vector" pure_ Transfer.Pair.spec Transfer.begin?
def visit := own "Transfer.Slot.visit" pair "loans the next source resident, yielding the corresponding old destination resident"
  "exhaustion of either side retains the scan" pure_ Transfer.Slot.visit Transfer.visit?
def replace := own "Transfer.Slot.put" pair "moves the supplied resident into the vacancy and advances the source index"
  "a missing vacancy retains the slot and replacement" pure_ Transfer.Slot.put Transfer.put?
def close_ := own "Transfer.Slot.close" pair "returns the destination with its kept prefix, unread originals and suffix"
  no pure_ Transfer.Slot.close Transfer.close? "unread destination count"
private def input := "a representable slice of word residents"
def repeat_ := own "Repeat.Request.spec" (input++" and copy count") "returns the concatenation of the requested copies"
  "a product exceeding 64 bits refuses before allocation. Denial leaves the destination vacant"
  alloc Repeat.Request.spec Repeat.read? "source length times copy count"
def once := own "Repeat.Once.spec" input "copies the source into a new vector of exactly its length"
  "allocation denial leaves the destination vacant" alloc Repeat.Once.spec Repeat.Once.read? "source length"
def registry : Registry
  | "slice_to_vec",[_] => some (create false)
  | "vector_extend_from_slice",[_] => some (create true)
  | "slice_clone_next",[_] => some next
  | "slice_clone_put",[_] => some put
  | "slice_clone_cancel",[_] => some cancel
  | "slice_clone_finish",[_] => some (finish false)
  | "slice_clone_into_partial",[_] => some (finish true)
  | "slice_clone_from",[_] => some acquire
  | "slice_clone_from_next",[_] => some visit
  | "slice_clone_from_put",[_] => some replace
  | "slice_clone_from_finish",[_] => some close_
  | "slice_repeat_word",[] => some repeat_
  | "slice_to_vec_word",[] => some once
  | _,_ => none
end Catalog.Cloning

end ViveProofs.Libraries.Authored
