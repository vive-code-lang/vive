-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Adapter.Initializer
import Vive.Core.Reference.Library.Collection.Methods.Allocation

namespace ViveProofs.Libraries.Authored.Catalog.Allocation
open Vive.Core Reference Reference.Library Adapter Collection

def vector (heap : Bool) := Rule.ofCounted (Methods.Allocation.vector heap)
def list := Rule.ofCounted Methods.Allocation.list
def emptyDeque := Rule.ofCounted Methods.Allocation.emptyDeque
def tree (set : Bool) := Rule.ofCounted (Methods.Allocation.tree set)
def text (boxed empty : Bool) := Rule.ofCounted (Methods.Allocation.text boxed empty)
def row := Rule.ofCounted Methods.Allocation.row

/-- Resolve the result in the owning module, where a nominal type may
    have been renamed and its type parameters are still explicit. -/
def derivedZero (graph : Checked) (proc : Proc) (types : List Ty) : Option Rule := do
  let [dst] := proc.args | none
  let ty := dst.ty.subst (proc.params.zip types)
  let some item := Initializer.declared? graph ty | none
  return rule "Initializer.spec" "An empty input frame" ("Constructs the declared zero value of "++ty.spelling)
    "Always succeeds" "Preserves memory without attempting allocation" "constant"
    (Initializer.spec item) (Initializer.certify? item)

def registry : Registry := Rule.countedRegistry Methods.Allocation.registry
end ViveProofs.Libraries.Authored.Catalog.Allocation
