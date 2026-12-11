-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot
import Vive.HostView.C
import Vive.HostView.Projection

/-! Resolve host operations against one representation per translation unit. -/
namespace Vive.HostView

inductive ABI where
  | direct (binding : Option C.Binding)
  | callbacks

namespace ABI

/-- In the callback ABI, a record index uses the provider's fixed stride,
    while a text index calls its getter after passing the bounds check.
    Both ABIs compare the resulting byte slices in the worker itself. -/
def isCallback (abi : ABI) (slots : Array Core.Slot) (op : Op) (ok : Bool) : Bool :=
  match abi, op with
  | .direct _, _ => false
  | .callbacks, .field .. => true
  | .callbacks, .get _ src _ => ok && slots[src]!.ty == .host (.slice .text)
  | .callbacks, .shareBytes .. | .callbacks, .table .. | .callbacks, .textEq .. => false

def cBinding? : ABI → Option C.Binding
  | .direct binding => binding
  | .callbacks => none

def ctype (abi : ABI) (namePrefix : String) (kind : Kind) : String :=
  match abi with
  | .direct binding => C.ctype namePrefix kind binding
  | .callbacks => Projection.ctype kind

def declarations (abi : ABI) (namePrefix : String) (schema : List Core.Record) : List String :=
  match abi with
  | .direct binding => C.declarations namePrefix schema binding ++ C.projectionChecks namePrefix schema binding
  | .callbacks => Projection.declarations schema

def readField (abi : ABI) (schema : List Core.Record) (src record member : String)
    (index : Nat) (ty : Core.Ty) : String :=
  match abi with
  | .direct binding => C.readField src record member ty binding
  | .callbacks => Projection.readField schema src record index ty

def element (abi : ABI) (namePrefix : String) (schema : List Core.Record) (src index : String) (elem : Element) : String :=
  match abi with
  | .direct binding =>
    let cell := s!"((const {C.elementType namePrefix elem binding} *){src}.data)[{index}]"
    match elem with
    | .record _ => "&" ++ cell
    | .text => cell
  | .callbacks => Projection.element schema src index elem

def textEq (abi : ABI) (left right : String) : String :=
  match abi with
  | .direct _ => s!"{left}.len == {right}.len && (!{left}.len || !memcmp({left}.data, {right}.data, {left}.len))"
  | .callbacks => s!"vv_host_text_equal({left}, {right})"

end ABI
end Vive.HostView

