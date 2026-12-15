-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Methods.Windows
import Vive.Core.Reference.Library.Collection.Linked.Retry
import Vive.Core.Reference.Library.Collection.Linked.Walk
import Vive.Core.Reference.Library.Collection.Linked.CursorProof
import Vive.Core.Reference.Library.Collection.Linked.MutableRun
import Vive.Core.Reference.Library.Collection.Linked.VisitProof
import Vive.Core.Reference.Library.Collection.Linked.Into
import Vive.Core.Reference.Library.Collection.Linked.Commands
import Vive.Core.Reference.Library.Collection.Linked.AppendReader
import Vive.Core.Reference.Library.Collection.Linked.SplitReader
import Vive.Core.Reference.Library.Collection.Linked.ExtractRun
import Vive.Core.Reference.Library.Collection.Linked.ExtractProof

/-! The list readers track the sparse arena, links and sentinel endpoints.
    Mutable visits account for the temporary hole left by an extracted item. -/
namespace Vive.Core.Reference.Library.Collection.Methods.Linked
open Collection.Linked Adapter Adapter.Raw
variable [DecidableEq Instr]

private def ok := "Always succeeds"
private def given := "Always succeeds on the given input"

private def domain := "A represented doubly linked list of arbitrary resident values, with matching sparse count and sentinel endpoints"
private def segment := "A doubly linked segment with token endpoints and remaining count matching the unvisited nodes"
private def keep := "Preserves the arena, resident values and memory"
private def name := "Linked."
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

namespace Mutable
private def make (c : Collection.Contract) (name input result failure frame : String)
    (encode : I → Collection.Input) (spec : I → Call) (h : ∀ x,c.spec (encode x)=spec x) :=
  Windows.mathematical c ("Linked.Visit."++name) input result failure frame encode spec h
private def point := "An owned cursor with its logical prefix, focus and suffix or exhausted sentinel"
private def segment := "An owned list with a token naming both endpoints and exact remaining count of a linked segment"
private def vacancy := "An owned visit with the vacancy of the previously yielded node and an arbitrary replacement item"
private def empty := "An exhausted token refuses and is returned intact"
private def frame := "Retains the same memory, arena and resident items"
private def hole := "Opens one vacancy at the yielded item's handle. Preserves the remaining residents, all links and memory"
private def restored := "Fills the vacancy with the incoming item. Preserves the remaining residents, all links and memory"

def create := make Code.start "create" "A represented doubly linked list"
  "Moves the list into its mutable iterator, initially covering the complete sequence" given frame
  Full.input Visit.create Visit.start_eq
def size := make Code.left_ "left" segment "Reads the remaining count" given frame
  Collection.Linked.Window.input Visit.left Visit.length_eq
def finish := make Code.out "close" segment "Consumes the iterator and returns its list" given frame
  Collection.Linked.Window.input Visit.close Visit.close_eq
def take (b : Bool) := make (Code.transfer b) "take" segment
  "Yields the occupied node and a visitor carrying the advanced endpoints and remaining count" empty hole
  Collection.Linked.Window.input (Visit.take b) (Visit.take_eq b)
def put := make Code.put "put" vacancy
  "Settles the visitor with a replacement and returns the iterator" given restored Visit.Settling.input Visit.put Visit.put_eq
def inspect (extract : Bool) := make (Code.inspect extract) "inspect" point
  "Yields the focused item and a visitor carrying the same node handle" empty hole
  Cursor.Point.input (Visit.inspect extract) (Visit.inspect_eq extract)
def close := make Code.closeVisit "cursor" vacancy
  "Consumes the visitor, returning the cursor at the same focus" given restored Visit.Return.input Visit.cursor Visit.cursor_eq
def keep := make Code.keepVisit "keep" vacancy
  "Returns the replacement and advances to the next node of the extraction walk"
  given restored Visit.Keep.input Visit.keep Visit.keep_eq
end Mutable

namespace Consuming
private def domain := "A represented doubly linked list with distinct live nodes"
private def fixed := "Retains the list, its allocation and memory"
def remove (s : Removal.Mode) := rule "Vive.Core.Reference.Library.Collection.Linked.Removal.spec"
  (match s with | .cursor => "A represented list with its cursor focus" | _ => domain)
  "Transfers the selected item. Connects its neighbors, adds the vacated node to the free chain, and advances a cursor to the successor"
  "Refuses an empty endpoint or an exhausted cursor, returning its input"
  "Preserves memory and the original sequence with the selected node removed, retaining the same storage and all other items"
  "constant" (Removal.spec s) (Removal.certify? s)
private def make (c : Collection.Contract) (name result failure frame : String)
    (spec : Full → Call) (h : ∀ x,c.spec x.input=spec x) :=
  Windows.mathematical c ("Linked.Into."++name) domain result failure frame Full.input spec h
def start := make Into.from_ "open_" "Moves the list into its consuming iterator" ok fixed Into.open_ Into.build
def recover := make Into.remaining "rest_" "Returns the list of remaining items in order" ok fixed Into.rest_ Into.recover
def count := make Into.length "size" "Returns the remaining length" ok fixed Into.size Into.count
def release := make Into.dispose "finish" "Consumes the empty iterator and releases both backing allocations"
  "Refuses a nonempty iterator, returning it intact" "Records the retired link owner on success" Into.finish Into.release
end Consuming

def insert (m : Placement.Mode) := rule "Vive.Core.Reference.Library.Collection.Linked.Placement.spec"
  "A managed list with its logical sequence and free chain, an incoming value, and any required cursor focus"
  (match m with
   | .push true => "Appends the item to the list"
   | .push false => "Prepends the item to the list"
   | .cursor => "Inserts next to the cursor, retaining its focus. At exhaustion, insertion before appends and insertion after prepends")
  "Refuses unrepresentable growth or denied capacity, retaining the incoming owner and original logical list"
  "Reuses a free slot first, then an unissued slot, then grows the arena. Permits a partial link-array charge on refusal"
  "constant" (Placement.spec m) (Placement.certify? m)
def clear := rule "Vive.Core.Reference.Library.Collection.Linked.Clear.spec"
  "A represented doubly linked list with implicitly disposable elements"
  "Clears all entries, disposing of them in logical front-to-back order" "Always succeeds"
  "Retains the arena capacity for refill. The released node handles become the front of the free chain in reverse order"
  "live item" Clear.spec Clear.certify?

def append := rule "Vive.Core.Reference.Library.Collection.Linked.Append.spec"
  "Two managed lists under one memory and policy"
  "Leaves the receiver holding its original sequence followed by the donor items, with the donor empty"
  "Refuses a failed reservation before moving items, retaining both input sequences"
  "Keeps both arena owners and their directory invariants. Moves the shorter sequence and charges only the larger allocation’s growth"
  "shorter list length" Append.spec Append.certify?
def cut := rule "Vive.Core.Reference.Library.Collection.Linked.Split.spec"
  "A managed list and a cut index"
  "Keeps the prefix and returns the suffix starting at the cut"
  "Refuses an invalid cut or denied allocation, retaining the original list and a vacant output"
  "Allocates for the shorter partition, moving it into a new arena. The original arena retains the longer partition"
  "shorter partition length" Split.spec Split.certify?

namespace Filtering
private def domain := "A represented list with a processed prefix and an unvisited suffix"
private def frame := "Preserves the sequence, its arrays and memory"
def make := Windows.mathematical Extract.build "Linked.Extract.make" domain
  "Begins a lazy extraction at the front" given frame Full.input Extract.make Extract.make_eq
def close := Windows.mathematical Extract.recover "Linked.Extract.close" domain
  "Recovers the list with its processed prefix and untouched suffix" given frame Extract.Scan.input Extract.close Extract.close_eq
def take := rule "Vive.Core.Reference.Library.Collection.Linked.Extract.remove"
  "A suspended visitor holding the vacant slot of the selected node between two represented segments"
  "Unlinks the vacancy, returning the scan at its successor. The caller retains the item" given
  "Preserves the two arrays and memory, adding the vacant handle to the free chain"
  "constant" Extract.remove Extract.certify?
end Filtering

def registry : Registry
  | name,[_] => do
    if !(name.startsWith "list_") then none
    match name.drop 5 with
    | "cursor" => some enter
    | "cursor_close" => some leave
    | "cursor_current" => some peek
    | "cursor_step" => some move
    | "front" => some (first false)
    | "back" => some (first true)
    | "iter" => some create
    | "iter_len" => some measure
    | "iter_next" => some (next false)
    | "iter_next_back" => some (next true)
    | "reserve" => some reserve
    | "iter_mut" => some Mutable.create
    | "iter_mut_len" => some Mutable.size
    | "iter_mut_next" => some (Mutable.take false)
    | "iter_mut_next_back" => some (Mutable.take true)
    | "iter_mut_put" => some Mutable.put
    | "iter_mut_close" => some Mutable.finish
    | "cursor_open" => some (Mutable.inspect false)
    | "visit_close" => some Mutable.close
    | "extract_next" => some (Mutable.inspect true)
    | "extract_keep" => some Mutable.keep
    | "pop_front" => some (Consuming.remove (.pop false false))
    | "pop_back" => some (Consuming.remove (.pop false true))
    | "cursor_remove" => some (Consuming.remove .cursor)
    | "into_iter" => some Consuming.start
    | "into_remaining" => some Consuming.recover
    | "into_len" => some Consuming.count
    | "into_next" => some (Consuming.remove (.pop true false))
    | "into_next_back" => some (Consuming.remove (.pop true true))
    | "into_release_empty" => some Consuming.release
    | "clear" => some clear
    | "push_front" => some (insert (.push false))
    | "push_back" => some (insert (.push true))
    | "cursor_insert" => some (insert .cursor)
    | "split_off" => some cut
    | "append" => some append
    | "extract_if" => some Filtering.make
    | "extract_close" => some Filtering.close
    | "extract_take" => some Filtering.take
    | _ => none
  | _,_ => none

end Vive.Core.Reference.Library.Collection.Methods.Linked
