-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Visits
import Vive.Core.Reference.Interleaving.Separation

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving Scheduler
open FrameOccupancy.Composition (Inputs)

/-- Destination effects extend the ownership account with pending
    values. They use the same split and write grants as ordinary tasks. -/
theorem Certificate.separated (c : Certificate src p entry) (control : Hosted.Control p c.names)
    (grants : Hosted.permissions p c.names) (plan : Hosted.Partitions p c.names)
    (typed : Inputs p.records c.root.decl args) (exclusive : Hosted.ExclusiveArgs p.records c.root args)
    (store : Valid p.records tags w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Hosted.Captures p w.memory (Hosted.Isolated p.records) c.root args t v.memory := by
  have first := c.began typed
  exact (first.start.ranWith control answers accounted store (by rwa [Hosted.total_start]) allowed ran
    (Hosted.Captures p w.memory (Hosted.Isolated p.records) c.root args)
    (Hosted.Captures.start first.proc typed grants) (fun live event held => by
      have visits := live.visits control
      have cuts := visits.isolated plan control (Bool.and_eq_true_iff.mp grants).1 first.proc (fun _ => exclusive)
      exact held.step event control grants visits cuts)).1

end Vive.Core.Reference.Ownership.Arena
