-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Exclusive child parameters before and after worker lowering. -/
namespace Vive.Core.ExclusiveSlices

def element? : Ty → Option Ty
  | .named "mutslice" [t] => some t
  | _ => none

def children (d : Proc) := d.args.takeWhile fun s => (element? s.ty).isSome

/-- A worker's children share the element type of its backing buffer.
    Each start slot keeps the name of the parameter it replaced. -/
def namedChildren (worker : Proc) : List Slot :=
  worker.childWindows.filterMap fun w => do
    let .buf elem := (← worker.args.head?).ty | none
    let name ← worker.sourceSlots.lookup (← worker.slots[w.first]?).name
    return {name,ty := .named "mutslice" [elem],live := true}

end Vive.Core.ExclusiveSlices
