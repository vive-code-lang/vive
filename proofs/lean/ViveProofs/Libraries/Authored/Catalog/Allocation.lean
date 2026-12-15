-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Adapter.Initializer
import Vive.Core.Reference.Library.Collection.Laws.Construction.Directory
import Vive.Core.Reference.Library.Collection.Laws.Construction.Text

/-! Empty collection creation with exact compound allocation and
    reverse release on refusal. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Allocation
open Reference.Library.Collection
def create (c : Reference.Library.Collection.Contract) (p : Reference.Library.Collection.Input → Construction.Plan)
    (h : ∀ x, c.spec x = (p x).spec x) (model result failure : String) (input := "The requested capacity as a word") :=
  Windows.mathematical c ("Construction."++model) input result failure
    "Successful creation returns every acquisition in the specified owner. Refusal preserves the inputs and rolls back the granted prefix in reverse order"
    id (fun x => (p x).spec x) h
private def bad := "Refuses unrepresentable capacity or an allocation denial"
def vector (heap : Bool) := create (Construction.vector heap) (Construction.dense · heap) Construction.vector_exact "dense"
  "Creates an empty collection at exactly the requested capacity" "Refuses an allocation denial"
def list := create Construction.Linked.init Construction.Linked.expected Construction.Linked.exact "Linked.expected"
  "Creates an empty list with two link words per reserved entry" bad
def emptyDeque := Windows.mathematical Construction.EmptyDeque.plan "Construction.EmptyDeque.result" "An empty input frame"
  "Returns a ring of length and capacity zero with head zero" "Always succeeds"
  "Retains memory without attempting allocation" id Construction.EmptyDeque.result Construction.EmptyDeque.exact
def tree (set : Bool) := create (Construction.Tree.init set) (Construction.Tree.expected · set) (Construction.Tree.exact · set) "Tree.expected"
  "Creates an empty tree, reserving at least four entries. Allocates nodes, links and entries in that order" bad
def text (boxed empty : Bool) := create (Construction.Text.init boxed empty)
  (Construction.Text.expected · boxed empty) (Construction.Text.exact · boxed empty) "Text.expected"
  "Creates an empty byte sequence. Stores the logical capacity and reserves the next multiple of eight bytes"
  (if empty then "Always succeeds without an allocation attempt" else bad)
  (if empty then "An empty input frame" else "The requested capacity as a word")
def row := create Construction.Row.init Construction.Row.expected Construction.Row.exact "Row.expected" "Creates an empty row vector, reserving width times capacity cells" bad
  "An owned row width and a capacity word"

/-- Resolve the result in the owning module, where a nominal type may
    have been renamed and its type parameters are still explicit. -/
def derivedZero (graph : Checked) (proc : Proc) (types : List Ty) : Option Rule := do
  let [dst] := proc.args | none
  let ty := dst.ty.subst (proc.params.zip types)
  let some item := Initializer.declared? graph ty | none
  return rule "Initializer.spec" "An empty input frame" ("Constructs the declared zero value of "++ty.spelling)
    "Always succeeds" "Preserves memory without attempting allocation" "constant"
    (Initializer.spec item) (Initializer.certify? item)

def registry : Registry
  | "vector_init",[_] => some (vector false)
  | "heap_init",[_] => some (vector true)
  | "list_init",[_] => some list
  | "#`zero_5_Deque",[_] => some emptyDeque
  | "btree_init",[_,_] => some (tree false)
  | "btree_set_init",[_] => some (tree true)
  | "byte_vector_with_capacity",[] => some (text false false)
  | "utf8_string_with_capacity",[] => some (text true false)
  | "utf8_string_new",[] => some (text true true)
  | "row_vector_with_capacity",[_,_] => some row
  | _,_ => none
end Allocation
end Catalog

end ViveProofs.Libraries.Authored
