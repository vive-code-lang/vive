-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Tasks
import Vive.C.Service.Runtime.State

/-!
# Publication state at an entry and a call

Binding a new frame preserves the global ticket counter and both
pointer values. The service initializes them to zero and null.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

def snapshot (w : World) : Runtime.Publication := ⟨w.tickets,w.first,w.libraries.publication⟩

theorem bindArgs {defs : Definitions} (ran : defs.bindArgs n w args rows reserved seen = some a) :
    snapshot a.world = snapshot w := by
  unfold Definitions.bindArgs at ran
  repeat' first
    | solve | cases Option.some.inj ran; rfl
    | obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran

theorem start {defs : Definitions} (ran : defs.start input = some a) :
    snapshot a.world = {} := by
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  exact bindArgs ran

end Vive.C.Service.Body.Scheduling.Publishing
