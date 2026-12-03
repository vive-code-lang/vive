-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Linked.Into

/-! Removing a node, including through a consuming iterator, transfers
    its item and keeps the survivors linked in their original order. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace LinkedRemoval
open Collection.Linked
private def domain := "A represented doubly linked list with distinct live nodes"
private def fixed := "Retains the list, its allocation and memory"
private def ok := "Always succeeds"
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
def method : String → Option Rule
  | "list_pop_front" => some (remove (.pop false false))
  | "list_pop_back" => some (remove (.pop false true))
  | "list_cursor_remove" => some (remove .cursor)
  | "list_into_iter" => some start
  | "list_into_remaining" => some recover
  | "list_into_len" => some count
  | "list_into_next" => some (remove (.pop true false))
  | "list_into_next_back" => some (remove (.pop true true))
  | "list_into_release_empty" => some release
  | _ => none
def registry : Registry | name,[_] => method name | _,_ => none
end LinkedRemoval
end Catalog

end ViveProofs.Libraries.Authored
