-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Linked.MutableRun
import Vive.Core.Reference.Library.Collection.Linked.VisitProof

/-! Mutable visits expose a single owned node and a token that
    remembers its empty slot and both remaining endpoints. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace LinkedOwned
open Collection.Linked
open Collection.Linked (Window)
private def make (c : Collection.Contract) (name input result failure frame : String)
    (encode : I → Collection.Input) (spec : I → Call) (h : ∀ x,c.spec (encode x)=spec x) :=
  Windows.mathematical c ("Linked.Visit."++name) input result failure frame encode spec h
private def point := "An owned cursor with its logical prefix, focus and suffix or exhausted sentinel"
private def segment := "An owned list with a token naming both endpoints and exact remaining count of a linked segment"
private def vacancy := "An owned visit with the vacancy of the previously yielded node and an arbitrary replacement item"
private def empty := "An exhausted token refuses and is returned intact"
private def ok := "Always succeeds on the given input"
private def frame := "Retains the same memory, arena and resident items"
private def hole := "Opens one vacancy at the yielded item's handle. Preserves the remaining residents, all links and memory"
private def restored := "Fills the vacancy with the incoming item. Preserves the remaining residents, all links and memory"

def create := make Code.start "create" "A represented doubly linked list"
  "Moves the list into its mutable iterator, initially covering the complete sequence" ok frame
  Full.input Visit.create Visit.start_eq
def size := make Code.left_ "left" segment "Reads the remaining count" ok frame
  Collection.Linked.Window.input Visit.left Visit.length_eq
def finish := make Code.out "close" segment "Consumes the iterator and returns its list" ok frame
  Collection.Linked.Window.input Visit.close Visit.close_eq
def take (b : Bool) := make (Code.transfer b) "take" segment
  "Yields the occupied node and a visitor carrying the advanced endpoints and remaining count" empty hole
  Collection.Linked.Window.input (Visit.take b) (Visit.take_eq b)
def put := make Code.put "put" vacancy
  "Settles the visitor with a replacement and returns the iterator" ok restored Visit.Settling.input Visit.put Visit.put_eq
def inspect (extract : Bool) := make (Code.inspect extract) "inspect" point
  "Yields the focused item and a visitor carrying the same node handle" empty hole
  Cursor.Point.input (Visit.inspect extract) (Visit.inspect_eq extract)
def close := make Code.closeVisit "cursor" vacancy
  "Consumes the visitor, returning the cursor at the same focus" ok restored Visit.Return.input Visit.cursor Visit.cursor_eq
def keep := make Code.keepVisit "keep" vacancy
  "Returns the replacement and advances to the next node of the extraction walk"
  ok restored Visit.Keep.input Visit.keep Visit.keep_eq
def method : String → Option Rule
  | "list_iter_mut" => some create
  | "list_iter_mut_len" => some size
  | "list_iter_mut_next" => some (take false)
  | "list_iter_mut_next_back" => some (take true)
  | "list_iter_mut_put" => some put
  | "list_iter_mut_close" => some finish
  | "list_cursor_open" => some (inspect false)
  | "list_visit_close" => some close
  | "list_extract_next" => some (inspect true)
  | "list_extract_keep" => some keep
  | _ => none
def registry : Registry | name,[_] => method name | _,_ => none
end LinkedOwned
end Catalog

end ViveProofs.Libraries.Authored
