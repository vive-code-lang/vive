-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Collection.Joining.Words.Reader
import Vive.Core.Reference.Library.Collection.Joining.Setter
import Vive.Core.Reference.Library.Collection.Joining.Lookup.Reader
import Vive.Core.Reference.Library.Collection.Joining.Opening.Reader
import Vive.Compiler.Correspondence.Equality

/-! Functional contracts for the two nested-vector join
    protocols and their direct scalar counterpart. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Joining
open Reference.Library.Collection.Joining
private def operation {I : Type} (name pre ok refusal frame : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q))
    (unit := "constant") := rule ("Collection.Joining."++name) pre ok refusal frame unit spec reader
private def input := "a slice of initialized vectors and any separator, with representable individual lengths"
private def visit := "a settled or pending cursor over matching row and separator segments"
private def allocation := "retains input descriptors and issues one exact request for a representable total"
private def refusal := "overflow or denial leaves the result vacant"
private def retain := "preserves source descriptors and memory, transferring the scan or slot through its declared role"
private def total := "total"
def begin_ (m : Bool) := operation "State.spec" input "opens a scan with the exact capacity and count, including gaps between empty rows"
  refusal allocation (State.spec m) (Opening.begin? m) "row count"
def next (m : Bool) := operation "State.next" visit "loans the first unread resident in source order, skipping exhausted segments"
  "exhaustion retains the settled cursor" retain (State.next (m:=m)) (Lookup.read? m) "remaining segment count"
def put (m : Bool) := operation "Visit.spec" "a pending slot with a current source loan and a supplied clone"
  "appends the clone and advances one position" total retain (Visit.spec (m:=m)) (store? m)
def retry (m : Bool) := operation "State.retry" visit "returns the settled cursor at the same position"
  total retain (State.retry (m:=m)) (retry? m)
def close (m early : Bool) := operation "finish" visit "returns the initialized prefix of supplied clones"
  (if early then total else "pending originals retain the cursor") retain (finish m early) (finish? m early)
def words := operation "Words.spec" (input++", with a word separator")
  "intercalates the separator between all adjacent rows, including empty rows" refusal allocation
  Words.spec Words.read? "row count"
def registry : Registry
  | "slice_join_words",[] => some words
  | "slice_concat",[_] => some (begin_ false)
  | "slice_join",[_] => some (begin_ true)
  | "slice_concat_next",[_] => some (next false)
  | "slice_join_next",[_] => some (next true)
  | "slice_concat_put",[_] => some (put false)
  | "slice_join_put",[_] => some (put true)
  | "slice_concat_retry",[_] => some (retry false)
  | "slice_join_retry",[_] => some (retry true)
  | "slice_concat_finish",[_] => some (close false false)
  | "slice_join_finish",[_] => some (close true false)
  | "slice_concat_into_partial",[_] => some (close false true)
  | "slice_join_into_partial",[_] => some (close true true)
  | _,_ => none
end Catalog.Joining

end ViveProofs.Libraries.Authored
