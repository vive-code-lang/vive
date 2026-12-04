-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Reader
import Vive.Core.Reference.Library.Collection.Separator.Finish
import Vive.Core.Reference.Library.Collection.Separator.Parts

/-! Selected roles for bounded and unbounded splitting
    from either end of a shared source. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Separator
open Reference.Library.Collection.Separator
private def op {I : Type} (name domain yes no : String) (spec : I → Reference.Library.Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q)) :=
  rule ("Collection.Separator."++name) domain yes no
    "preserves the source window and memory, transferring the current role on success" "constant" spec reader
def start (r c : Bool) := op "begin_" "a slice with representable length and any requested limit"
  "issues the entire window with its initial direction and piece budget" "total" (begin_ r c) (start? r c)
def next (b : Bool) := op "enter" "an in-bounds iterator with representable budget"
  "starts scanning from the selected end" "spent budget retains the iterator" (enter b) (begin? b)
def probe := op "Scan.ask" "an active scanning role" "lends the next resident for the predicate"
  "a boundary, delimiter or final capped part retains the scan" Scan.ask ask?
def reply := op "Reply.spec" "a pending predicate question and any word answer"
  "a nonzero answer marks this delimiter, zero advances to the next position" "total" Reply.spec respond?
def finish := op "Scan.finish" "an active scan" "returns the part without its delimiter and the updated iterator"
  "a pending question retains the scan" Scan.finish finish?
def method : Registry
  | "slice_split",[_] => some (start false false)
  | "slice_rsplit",[_] => some (start true false)
  | "slice_splitn",[_] => some (start false true)
  | "slice_rsplitn",[_] => some (start true true)
  | "slice_split_next",[_,_] => some (next false)
  | "slice_split_next_back",[_] => some (next true)
  | "slice_split_probe",[_,_] => some probe
  | "slice_split_answer",[_,_] => some reply
  | "slice_split_finish",[_,_] => some finish
  | _,_ => none
def registry (rs : List Record) : Registry
  | "slice_split_next_equal",[t,_] => some (Splitting.Equal.rule rs t false)
  | "slice_split_next_back_equal",[t] => some (Splitting.Equal.rule rs t true)
  | name,types => method name types
end Catalog.Separator

end ViveProofs.Libraries.Authored
