-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Shape
import Vive.Core.Native.ViewC.Lanes.Inputs

/-! The source state supplies the bound, seek word, cursor
    and view. The backedge returns to the same parsed prelude. -/
namespace Vive.Core.Native.ViewC.Seeking

open Group (Member occupiedSlot)
open C.Views.Seeking (Plan Shape)

abbrev supplies (f : Member p texts) (pc : Nat) (shape : Shape f.worker plan) :=
  occupiedSlot f pc shape.pos.source .bytes ∧ occupiedSlot f pc shape.pos.cursor .word ∧
  Lanes.readable f pc plan.limit ∧ Lanes.readable f pc plan.key

structure Ready (f : Member p texts) (pc : Nat) (plan : Plan) where
  shape : Shape f.worker plan
  head : f.worker.fetch plan.head = some (.seeking plan)
  inputs : supplies f pc shape

def check (f : Member p texts) (pc : Nat) (plan : Plan) : Option (Ready f pc plan) := do
  let t ← C.Views.Seeking.shape f.worker plan
  if h : f.worker.fetch plan.head = some (.seeking plan) ∧ supplies f pc t then return ⟨t,h.1,h.2⟩
  none

end Vive.Core.Native.ViewC.Seeking
