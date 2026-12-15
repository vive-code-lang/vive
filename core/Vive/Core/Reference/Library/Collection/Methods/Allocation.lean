-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Methods.Windows
import Vive.Core.Reference.Library.Collection.Laws.Construction.Directory
import Vive.Core.Reference.Library.Collection.Laws.Construction.Text

/-! Empty collection creation with exact compound allocation and
    reverse release on refusal. -/
namespace Vive.Core.Reference.Library.Collection.Methods.Allocation
open Adapter.Raw

private def swap (c : Adapter.Call) := {c with args := c.args.reverse, out := c.out.reverse}

private theorem resultLast_spec (c : Collection.Contract) (x : Collection.Input) :
    (Construction.resultLast c).spec x = swap (c.spec x) := by
  simp [Construction.resultLast,swap,Collection.Contract.spec,Collection.Contract.answer,interpret,
    Adapter.Diagram.eval_bind,Adapter.Diagram.eval]

private def create (first : Bool) (c : Collection.Contract) (p : Collection.Input → Construction.Plan)
    (h : ∀ x, c.spec x = (p x).spec x) (model result failure : String) (input := "The requested capacity as a word") :=
  Windows.mathematical (if first then Construction.resultLast c else c) ("Construction."++model) input result failure
    "Successful creation returns every acquisition in the specified owner. Refusal preserves the inputs and rolls back the granted prefix in reverse order"
    id (fun x => if first then swap ((p x).spec x) else (p x).spec x)
    (by intro x; cases first <;> simp [resultLast_spec,h])

private def bad := "Refuses unrepresentable capacity or an allocation denial"
def vector (heap : Bool) (first := false) := create first (Construction.vector heap)
  (Construction.dense · heap) Construction.vector_exact "dense"
  "Creates an empty collection at exactly the requested capacity" "Refuses an allocation denial"
def list (first := false) := create first Construction.Linked.init Construction.Linked.expected Construction.Linked.exact "Linked.expected"
  "Creates an empty list with two link words per reserved entry" bad
def emptyDeque := Windows.mathematical Construction.EmptyDeque.plan "Construction.EmptyDeque.result" "An empty input frame"
  "Returns a ring of length and capacity zero with head zero" "Always succeeds"
  "Retains memory without attempting allocation" id Construction.EmptyDeque.result Construction.EmptyDeque.exact
def tree (set : Bool) (first := false) := create first (Construction.Tree.init set)
  (Construction.Tree.expected · set) (Construction.Tree.exact · set) "Tree.expected"
  "Creates an empty tree, reserving at least four entries. Allocates nodes, links and entries in that order" bad
def text (boxed empty : Bool) := create false (Construction.Text.init boxed empty)
  (Construction.Text.expected · boxed empty) (Construction.Text.exact · boxed empty) "Text.expected"
  "Creates an empty byte sequence. Stores the logical capacity and reserves the next multiple of eight bytes"
  (if empty then "Always succeeds without an allocation attempt" else bad)
  (if empty then "An empty input frame" else "The requested capacity as a word")
def row := create false Construction.Row.init Construction.Row.expected Construction.Row.exact "Row.expected"
  "Creates an empty row vector, reserving width times capacity cells" bad
  "An owned row width and a capacity word"

def registry (capacityFirst := false) : Registry
  | "vector_init",[_] => some (vector false capacityFirst)
  | "heap_init",[_] => some (vector true capacityFirst)
  | "list_init",[_] => some (list capacityFirst)
  | "#`zero_5_Deque",[_] => some emptyDeque
  | "btree_init",[_,_] => some (tree false capacityFirst)
  | "btree_set_init",[_] => some (tree true capacityFirst)
  | "byte_vector_with_capacity",[] => some (text false false)
  | "utf8_string_with_capacity",[] => some (text true false)
  | "utf8_string_new",[] => some (text true true)
  | "row_vector_with_capacity",[_,_] => some row
  | _,_ => none
end Vive.Core.Reference.Library.Collection.Methods.Allocation
