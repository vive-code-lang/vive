-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.OperandCases
import Vive.Core.IR.Word

namespace Vive.HostView

/-- An immutable host region lasts for the call. Records are described by
    named accessors, so a Rust provider can keep its own physical layout. -/
inductive Element where
  | text | record (name : String)
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

inductive Kind where
  | text | record (name : String) | slice (element : Element)
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

def Element.type : Element → Kind
  | .text => .text
  | .record n => .record n

def Kind.spelling : Kind → String
  | .text => "str" | .record n => n
  | .slice .text => "slice<str>" | .slice (.record n) => "slice<" ++ n ++ ">"

open scoped Vive.Operand in
with_operand_fields Op
inductive Operation (Slot Word : Type) where
  | field (write.dst source : Slot) (record member : String) (index : Nat)
  | get (write.dst address.source : Slot) (index : Word)
  /-- The home names frame storage for the fixed list of borrowed byte descriptors. -/
  | table (write.dst address.home : Slot) (address.rows : List Slot)
  | textEq (a b : Slot)
  | shareBytes (write.dst address.source : Slot)
  deriving Repr, Inhabited

abbrev Op := Operation Nat Vive.Core.IR.Arg

def Operation.destination : Op → Option Nat
  | .field d .. | .get d .. | .table d .. | .shareBytes d _ => some d
  | .textEq .. => none

local macro_rules
| `(hostReads ($op:term)) => Operand.inputs Operation.fieldRoles op

def Operation.reads (op : Op) : List Nat := hostReads (op)

def Operation.mayFail : Op → Bool
  | .get .. | .textEq .. => true
  | .shareBytes .. | .field .. | .table .. => false

namespace Op
export Operation (destination reads mayFail)
end Op

end Vive.HostView
