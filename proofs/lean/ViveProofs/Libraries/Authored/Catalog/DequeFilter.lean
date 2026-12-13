-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Probe
import ViveProofs.Libraries.Authored.DequeFilter.Visit
import ViveProofs.Libraries.Authored.DequeFilter.Keep
import ViveProofs.Libraries.Authored.DequeFilter.Close
import ViveProofs.Libraries.Authored.Rule

namespace ViveProofs.Libraries.Authored.Catalog.Retention
open Vive.Core Reference.Library
open Reference.Library.Collection.Delegate (lift)
open DequeFilter
private def op {I : Type} (name domain result refusal : String) (spec : I → Adapter.Call)
    (read : (p : Checked) → (q : CheckedProc) → Option (Adapter.Implementation spec p q))
    (unit := "constant") :=
  rule ("ViveProofs.Libraries.Authored.DequeFilter."++name) domain result refusal
    "Preserves head, capacity and memory, including all unvisited residents" unit spec read
private def scan := "A deque cursor over a kept prefix, a vacant gap and an unvisited suffix"
private def pending := "An exclusive pending cursor after taking one original"
private def exhausted := "Refuses an exhausted cursor, preserving its state"
def start := op "start" "A valid circular deque" "Opens a scan at its first original" "total"
  DequeFilter.start (lift _ Collection.Ring.Request.input started)
def probe := op "Cursor.probe" scan "Lends the first unvisited original" exhausted
  Cursor.probe (lift _ Cursor.input Cursor.probed)
def keep := op "Cursor.keep" scan "Appends the original to the retained prefix and advances" exhausted
  Cursor.keep (lift _ Cursor.input Cursor.retains)
def next := op "Cursor.next" scan "Transfers the original to the caller with a pending visit" exhausted
  Cursor.next (lift _ Cursor.input Cursor.taken)
def put := op "Pending.put" pending "Appends the supplied replacement to the kept prefix" "total"
  Pending.put (lift _ Pending.input Pending.filled)
def leave := op "Pending.leave" pending "Resumes the cursor with the original omitted" "total"
  Pending.leave (lift _ Pending.input Pending.left)
def close := op "Cursor.close" scan "Returns the kept prefix followed by the untouched suffix" "total"
  Cursor.close Loop.read? "unvisited elements moved across a gap"
def registry : Registry
  | "deque_filter",[_] => some start
  | "deque_filter_probe",[_] => some probe
  | "deque_filter_keep_current",[_] => some keep
  | "deque_filter_next",[_] => some next
  | "deque_filter_put",[_] => some put
  | "deque_filter_omit",[_] => some leave
  | "deque_filter_close",[_] => some close
  | _,_ => none
end ViveProofs.Libraries.Authored.Catalog.Retention
