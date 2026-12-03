-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Linked.Retry
import Vive.Core.Reference.Library.Collection.Linked.Walk
import Vive.Core.Reference.Library.Collection.Linked.CursorProof

/-! Linked-list contracts state the logical node sequence and retain
    the physical links required to follow either end. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Linked
open Reference.Library.Collection.Linked
private def domain := "A represented doubly linked list of arbitrary resident values, with matching sparse count and sentinel endpoints"
private def segment := "A doubly linked segment with token endpoints and remaining count matching the unvisited nodes"
private def keep := "Preserves the arena, resident values and memory"
private def name := "Linked."
private def ok := "Always succeeds"
def first (back : Bool) := Windows.mathematical (Code.item back) (name++"Full.endpoint") domain
  (if back then "Borrows the logical last item" else "Borrows the logical first item")
  "Refuses an empty list" keep Full.input (Full.endpoint back) (Collection.Linked.loan back)
def create := Windows.mathematical Code.create (name++"Full.start") domain
  "Creates a token covering the complete list in logical order" ok keep Full.input Full.start creation
def measure := Windows.mathematical Code.size (name++"Window.size") segment
  "Returns the exact remaining count" ok keep Collection.Linked.Window.input Collection.Linked.Window.size remaining
def next (back : Bool) := Windows.mathematical (Code.step back) (name++"Window.step") segment
  "Borrows the selected endpoint and advances along its link"
  "Refuses exhaustion, retaining the token" "Keeps the arena and memory. Both ends share a single decreasing count"
  Collection.Linked.Window.input (Collection.Linked.Window.step back) (Collection.Linked.transfer back)
def reserve := Windows.mathematical Reserve.reserve (name++"Reserve.spec") "An arena with a representable entry count and a requested total capacity"
  "Ensures the requested total capacity. Grows links before entries, using geometric sizing where representable"
  "Refuses unrepresentable growth or an allocation denial. Refusal after growing links retains the enlarged link storage"
  "Keeps the logical sequence and every original entry. Charges the granted extensions"
  Reserve.Request.input Reserve.spec Reserve.exact
private def point := "An owned list and its focus, represented by a logical prefix, current node and suffix or an exhausted sentinel"
private def absent := "Refuses an exhausted focus"
def enter := Windows.mathematical Code.enter (name++"Cursor.enter") domain
  "Moves the list into a cursor focused at the selected end, or the sentinel on emptiness" ok keep
  Cursor.Start.input Cursor.enter Cursor.enter_eq
def leave := Windows.mathematical Code.leave (name++"Cursor.leave") point
  "Returns the list by consuming its cursor" ok keep Cursor.Point.input Cursor.leave Cursor.leave_eq
def peek := Windows.mathematical Code.cursorItem (name++"Cursor.peek") point
  "Borrows the focused item" absent keep Cursor.Point.input Cursor.peek Cursor.peek_eq
def move := Windows.mathematical Code.move (name++"Cursor.step") point
  "Shifts the cursor to the previous or next item as requested"
  "Moving off the end returns an exhausted cursor. Moving from exhaustion retains the cursor"
  keep Cursor.Move.input Cursor.step Cursor.step_eq
def method : String → Option Rule
  | "list_cursor" => some enter
  | "list_cursor_close" => some leave
  | "list_cursor_current" => some peek
  | "list_cursor_step" => some move
  | "list_front" => some (first false)
  | "list_back" => some (first true)
  | "list_iter" => some create
  | "list_iter_len" => some measure
  | "list_iter_next" => some (next false)
  | "list_iter_next_back" => some (next true)
  | "list_reserve" => some reserve
  | _ => none
def registry : Registry | name,[_] => method name | _,_ => none
end Linked
end Catalog

end ViveProofs.Libraries.Authored
