-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot
import Vive.Core.SSA.IR

/-! A value name can occur at several positions in the input frame.
    A named read can use its representative home only if the home
    has the same declared type. This also handles suppressed call edges
    on which distinct slots have the same vacant definition. -/
namespace Vive.Core.SSA

abbrev Naming := Nat → Value → Bool

/-- The builder uses the vacant key for a slot absent from the sparse row. -/
@[inline] def keyAt (fixed : Array Bool) (row : Std.TreeMap Nat Value) (i : Nat) :=
  (valueIn fixed row i).getD .vacant

def Graph.key (g : Graph) (pc : Nat) := keyAt g.fixedInputs g.values[pc]!

/-- Projection overlap and exclusive read permissions are checked on
    the original operand positions, before storage selection. -/
def scopedReads (layout : Array Slot) := layout.any fun s => s.placeHome.isSome || s.ty.isExclusiveView

def explicitRead (op : Core.Op) (i : Nat) :=
  op.foldOperands false (fun seen role j => seen || ((role matches .read) && i == j)) (fun seen _ => seen)

/-- A read may keep its own home or select a permitted home of the
    same type. Word reads and slot reads share this rule. -/
@[inline] def selectHome (slots : Array Slot) (homes : List (Value × Nat)) (allow : Nat → Bool) : Naming :=
  fun i v => match homes.lookup v with
    | none => false
    | some j => i == j || (Slot.typeAt? slots i == Slot.typeAt? slots j && allow j)

def selectWords (active : Bool) (slots : Array Slot) (homes : List (Value × Nat)) : Naming :=
  fun i v => active && selectHome slots homes (fun _ => true) i v

/-- Within a physical or mutable scope, choose a new value home
    only among the reads the source permission check already covers. -/
def selectSlot (scope : Bool) (slots : Array Slot) (homes : List (Value × Nat)) (op : Core.Op) : Naming :=
  selectHome slots homes fun j => !scope || explicitRead op j

def Binding.atHome (perm : Naming) (role : IR.Role) (b : Binding) : Binding :=
  match role,b with
  | .read,.value i (some v) .. => if perm i v then b else .place ⟨i⟩
  | _,_ => b

@[noinline] def bindWord (fixed : Array Bool) (row : Std.TreeMap Nat Value)
    (perm : Naming) : Arg → Word
  | .reg i =>
    let v := keyAt fixed row i
    if perm i v then .use v else .load ⟨i⟩
  | .lit n => .literal n

end Vive.Core.SSA
