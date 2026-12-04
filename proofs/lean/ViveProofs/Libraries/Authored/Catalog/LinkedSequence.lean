-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Linked.Commands

/-! Insertion binds a managed list, its vacant slots and an incoming
    owner to the new logical sequence and physical directory. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace LinkedSequence
open Collection.Linked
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
def registry : Registry
  | "list_clear",[_] => some clear
  | "list_push_front",[_] => some (insert (.push false))
  | "list_push_back",[_] => some (insert (.push true))
  | "list_cursor_insert",[_] => some (insert .cursor)
  | _,_ => none
end LinkedSequence
end Catalog

end ViveProofs.Libraries.Authored
