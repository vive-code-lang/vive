-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Parallel
import Vive.Core.Reference.Interleaving.Backing

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving Scheduler
open FrameOccupancy.Composition (Inputs)

variable {c : Certificate src p entry}

private theorem Active.live (a : Active c policy q args f) (control : Hosted.Control p c.names) :
    Hosted.Live src p c.names policy q args f := by
  obtain ⟨typed,parked⟩ := a.now.typed a.start.valid
  have known := Hosted.stays control a.start.proc a.past.choose_spec.1
  obtain ⟨_,here,_⟩ := a.now
  have inside := Hosted.currentPC (control.body known) (Hosted.plain a.start.body a.past.choose_spec.1) a.past.choose_spec.2
  refine ⟨a.past,inside,⟨known,typed,Hosted.plain a.start.body a.past.choose_spec.1,?_,?_,?_⟩,parked,a.start.valid⟩
  · intro _ _ _ _ _ site value
    obtain ⟨_,body,point⟩ := here
    cases (point.atSite body site).1 with
    | op check => exact Nat.le_of_eq (FrameOccupancy.Composition.unpack_size point.matched check value)
  · intro _ _ _ _ _ _ _ _ _ site target prep
    obtain ⟨member,cap,_⟩ := here.called site target prep
    exact ⟨⟨_,member,Hosted.found target⟩,cap.typed⟩
  · intro _ _ _ site l r
    obtain ⟨first,last⟩ := here.workers site l r
    exact ⟨⟨first.proc,first.valid⟩,last.proc,last.valid⟩

theorem Forest.visits (live : Forest c policy q args task) (control : Hosted.Control p c.names) :
    Hosted.Visits src p c.names policy q args task := by
  induction live with
  | active here => exact .active (here.live control)
  | done input exit path => exact .done input.valid.arity path exit.2
  | joining here site lf rf _ _ l r => exact .joining (here.live control) site lf rf l r

theorem Certificate.protectedBytes (c : Certificate src p entry) (control : Hosted.Control p c.names)
    (grants : Hosted.permissions p c.names) (typed : Inputs p.records c.root.decl args)
    (store : Valid p.records tags w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Hosted.Protected p.records c.root args w.memory v.memory := by
  intro view valid
  let k : Hosted.Watch p.records := ⟨view,Hosted.offers p.records c.root args view.region⟩
  have first := c.began typed
  have held := Hosted.startShield (k := k) typed.arity (Hosted.has_rights grants first.proc) (fun _ h => h)
  let guards task memory := Hosted.Shield k (k.returns c.root args) task ∧ k.guards w.memory memory
  have safe := first.start.ranWith control answers accounted store (by rwa [Hosted.total_start]) allowed ran guards
    ⟨.active held,Hosted.Watch.refl valid⟩ (fun live event h => by
      obtain ⟨kept,step⟩ := event.shielded control grants (live.visits control) h.1 h.2.1
      exact ⟨kept,Hosted.Watch.trans h.2 step⟩)
  exact safe.1.2

end Vive.Core.Reference.Ownership.Arena

