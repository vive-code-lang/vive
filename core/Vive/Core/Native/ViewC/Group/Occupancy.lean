-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Reference.FrameOccupancy.Layout

/-! The source occupancy mask and type of a candidate operand. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked}

def occupiedSlot (f : Member p texts) (pc i : Nat) (kind : Reference.FrameOccupancy.Composition.Layout) :=
  i < f.proc.decl.slots.length ∧ f.proc.occupiedAt pc i ∧
    Reference.FrameOccupancy.Composition.layout p.records (f.proc.decl.slots[i]?.getD default).ty = kind
instance : Decidable (occupiedSlot f pc i kind) := by unfold occupiedSlot; infer_instance

end Vive.Core.Native.ViewC.Group
