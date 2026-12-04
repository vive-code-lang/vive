-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call

/-! A wrapper borrows or exposes its inner state in slot 2, passes it
as the first formal and forwards the result in slot 1. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine

theorem forward (w : Worker p cert)
    (site : q.code[pc]? = some (.step (.call w.name [] [2,1] []) yes no))
    (callee : Returns p policy cost (frame w.proc #[inner,none]) m ok #[updated,item] m)
    (rest : Returns p policy n ⟨q,if ok then yes else no,#[outer,item,updated]⟩ m done out final) :
    Returns p policy (cost+1+n) ⟨q,pc,#[outer,none,inner]⟩ m done out final := by
  let s : Slots := #[outer,none,inner]
  have pass : ([2,1].map fun i => s[i]!).toArray = #[inner,none] := rfl
  have resumed : restoreArgs (moveArgs s [2,1]) [2,1] #[updated,item] = #[outer,item,updated] := rfl
  exact w.call site pass callee (by change 2 ≤ 2; decide) resumed rest

end Vive.Core.Reference.Library.VectorDrain
