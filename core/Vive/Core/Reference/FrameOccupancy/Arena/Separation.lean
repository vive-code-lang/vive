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
  have first : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  have start : Forest c policy c.root args (Execution.start c.root args banks) :=
    .active ⟨first,first.enter,⟨_,.root,.entry⟩⟩
  let captured := Hosted.Captures p w.memory (Hosted.Isolated p.records) c.root args
  have nextSteps {a : Task} {u : World} {state schedule} (before : Forest c policy c.root args a)
      (capture : captured a u.memory) (valid : Valid p.records tags u.memory)
      (funded : Hosted.total bond a state .capacity + pending .capacity u.memory ≤ u.memory.held)
      (ready : Authorized tags driver p cfg policy admit a (u,state) schedule)
      (steps : Hosted.run driver p cfg policy a (u,state) schedule admit = .ok (t,v,next)) : captured t v.memory := by
    induction schedule generalizing a u state with
    | nil => cases steps; exact capture
    | cons tick rest ih =>
      obtain ⟨⟨_,_,_⟩,step,more⟩ := Result.bind_ok steps
      have event := before.event control answers step
      obtain ⟨after,still,spent⟩ := Arena.event event control accounted before ready.1 valid (by omega)
      have visits := before.visits control
      have cuts := visits.isolated plan control (Bool.and_eq_true_iff.mp grants).1 first.proc (fun _ => exclusive)
      exact ih after (Hosted.Captures.step capture event control grants visits cuts) still
        (spent.funded funded) (ready.2 _ _ step) more
  exact nextSteps start (Hosted.Captures.start first.proc typed grants) store (by
    change Asset.capacity.frame (entrySlots _ _) + _ + _ ≤ _
    rwa [Asset.entry]) allowed ran

end Vive.Core.Reference.Ownership.Arena
