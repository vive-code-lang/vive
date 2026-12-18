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

/-- An operand can keep its position or use a home of the same type.
    A locked read must use its original position even for a shared key. -/
@[inline] def selectHome (locked : Bool) (slots : Array Slot) (homes : List (Value × Nat)) : Naming :=
  fun i v => (homes.lookup v).any fun j =>
    i == j || (!locked && Slot.typeAt? slots i == Slot.typeAt? slots j)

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
