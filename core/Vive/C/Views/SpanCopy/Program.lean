-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Path

/-! The native helper leaves one fitted iteration to the scalar
    fallback. Replay that iteration through its actual labels to
    resume after all address and sample scratch writes. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

def cost (w : Worker) (p : Plan) := ((shape w p).map Shape.length).getD 0

def Plan.resume (p : Plan) (j : Job) (w : Worker) (s : Slots) (m : Heap) : Option Frame := do
  let data ← j.history m j.skip
  let slots ← putWord w.vars s p.window.cursor (j.index j.skip)
  let .running f := Views.run w (cost w p) ⟨p.fallback,slots,data⟩ | none
  return f

end Vive.C.Views.SpanCopy
