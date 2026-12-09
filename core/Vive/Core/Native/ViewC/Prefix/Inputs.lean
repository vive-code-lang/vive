-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Read
import Vive.Core.Native.ViewC.Lanes.Inputs

/-! The vector preheader reads only occupied source positions.
    Its scalar reduction may use projected private temporaries. -/
namespace Vive.Core.Native.ViewC.Prefix
open Group (Member occupiedSlot)
open C.Views.Prefix (Plan Shape)

structure Ready (f : Member p texts) (pc : Nat) (plan : Plan) where
  shape : Shape f.worker plan
  dest : Nat
  result : C.Views.word? f.worker.vars shape.result = some dest
  view : occupiedSlot f pc shape.fields.view .bytes
  cursor : occupiedSlot f pc shape.fields.cursor .word
  state : occupiedSlot f pc shape.fields.state .word
  limit : Lanes.readable f pc plan.window.limit

def check (f : Member p texts) (pc : Nat) (plan : Plan) : Option (Ready f pc plan) := do
  let s ← C.Views.Prefix.inspect f.worker plan
  let dest ← (C.Views.word? f.worker.vars s.result).attach
  if ok : occupiedSlot f pc s.fields.view .bytes ∧ occupiedSlot f pc s.fields.cursor .word ∧
      occupiedSlot f pc s.fields.state .word ∧ Lanes.readable f pc plan.window.limit then
    return ⟨s,dest.val,dest.property,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  none

end Vive.Core.Native.ViewC.Prefix
