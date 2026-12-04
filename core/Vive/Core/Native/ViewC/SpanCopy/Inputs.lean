-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Program
import Vive.Core.Native.ViewC.Lanes.Inputs

/-! Source occupancy supplies both concrete descriptors, their
    offsets, the cursor, and the loop bound at the preheader. -/
namespace Vive.Core.Native.ViewC.SpanCopy

open Group (Member occupiedSlot)
open C.Views.SpanCopy (Plan Shape)

abbrev windows (f : Member p texts) (pc : Nat) (k : Shape f.worker plan) (d : Bool) :=
  occupiedSlot f pc (k.slots.toFields.side d) .bytes ∧ Lanes.readable f pc (plan.side d).base

abbrev incoming (f : Member p texts) (pc : Nat) (k : Shape f.worker plan) :=
  occupiedSlot f pc k.slots.cursor .word ∧ Lanes.readable f pc plan.window.limit ∧ windows f pc k false ∧ windows f pc k true

structure Ready (f : Member p texts) (pc : Nat) (plan : Plan) where
  shape : Shape f.worker plan
  len : C.Views.SpanCopy.cost f.worker plan = shape.length
  inputs : incoming f pc shape

def check (f : Member p texts) (pc : Nat) (plan : Plan) : Option (Ready f pc plan) := do
  let ⟨t,hit⟩ ← (C.Views.SpanCopy.shape f.worker plan).attach
  if ok : incoming f pc t then
    have got : C.Views.SpanCopy.shape f.worker plan = some t := hit
    return ⟨t,by rw [C.Views.SpanCopy.cost,got];rfl,ok⟩
  none

end Vive.Core.Native.ViewC.SpanCopy
