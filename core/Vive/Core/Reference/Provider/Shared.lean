-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Model
import Vive.Core.Reference.Provider.Shared.Accounting
import Vive.Core.Reference.Interleaving.Balance

namespace Vive.Core.Reference.Provider.Shared
open Interleaving FrameOccupancy Ownership

theorem bond_empty (start : bank host = fun _ => Cell.closed) : bond bank host a = 0 := by
  unfold bond
  rw [start]
  apply weight.zero
  intro _ _
  rfl

/-- At every actual prefix of a hosted worker tree, the initial and
    freshly acquired assets balance the current workers, saved callers,
    outstanding host inventory and released assets. The host promises
    the four lock transitions, never the final accounting equation. -/
theorem balanced {cert : Hosted.Certificate source p name} {w : Scheduler.World}
    (input : Composition.Inputs p.records cert.proc.decl args)
    (answers : Hosted.Respondent p cert.frame.names driver)
    (covered : covered p = true) (host : Law p driver bank)
    (funded : Asset.capacity.frame args + bond bank start .capacity ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Interleaving.Execution.start cert.proc args banks)
      (w,start) ticks admit = .ok (t,v,next)) :
    Balance (fun a => a.frame args + bond bank start a) w.memory (Hosted.total (bond bank) t next) v.memory :=
  Hosted.balanced input answers (accounted covered host) funded ran

end Vive.Core.Reference.Provider.Shared
