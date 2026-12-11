-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WrittenSlots

/-! Register operands and ordered return writes for a destination worker. -/
namespace Vive.Core.Destination.Worker

structure Registers where
  view : Nat
  ticket : Nat

def Registers.acts (r : Registers) (held : Bool) : DestinationOp Nat Arg → Bool
  | .claim d v _ => !held && d == r.ticket && v == r.view
  | .fill v d _ | .cancel v d => held && d == r.ticket && v == r.view
  | _ => false

def Registers.kept (r : Registers) (op : Op) :=
  Range.preservesSlot r.view op && Range.preservesSlot r.ticket op

/-- Position in the actual parameter list, accounting for the interpreter's
    ordered return writes. -/
def boundTo (args : List Nat) (actual formal : Nat) :=
  args[formal]? == some actual && !(args.drop (formal+1)).contains actual

def Registers.binds (caller callee : Registers) (args : List Nat) :=
  boundTo args caller.view callee.view && boundTo args caller.ticket callee.ticket

end Vive.Core.Destination.Worker
