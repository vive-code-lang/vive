-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Globals
import Vive.C.Service.Runtime.State

/-!
# Publication state at an entry and a call

Binding a new frame preserves the global ticket counter and both
pointer values. The service initializes them to zero and null.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

def snapshot (w : World) : Runtime.Publication := ⟨w.tickets,w.first,w.libraries.publication⟩

private def publication (g : Globals) : Runtime.Publication := ⟨g.tickets,g.first,g.libs.publication⟩

theorem bindArgs {defs : Definitions} (ran : defs.bindArgs n w args rows reserved seen = some a) :
    snapshot a.world = snapshot w := congrArg publication (Globals.bound ran)

theorem start {defs : Definitions} (ran : defs.start input = some a) :
    snapshot a.world = {} := congrArg publication (Globals.entry ran)

end Vive.C.Service.Body.Scheduling.Publishing
