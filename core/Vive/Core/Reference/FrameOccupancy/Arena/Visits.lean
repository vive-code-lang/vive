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

private theorem protectedRun {k : Hosted.Watch p.records} {w : World}
    (live : Forest c policy q args t) (control : Hosted.Control p c.names)
    (grants : Hosted.permissions p c.names) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (store : Valid p.records tags w.memory)
    (funds : Hosted.total bond t host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit t (w,host) ticks)
    (holds : Hosted.Shield k post t) (initial : Interleaving.valid w.memory k.view)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (next,v,after)) :
    k.guards w.memory v.memory := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact Hosted.Watch.refl initial
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,one,more⟩ := Result.bind_ok ran
    have chosen := live.event control answers one
    obtain ⟨state,valid,spent⟩ := Arena.event chosen control accounted live allowed.1 store (by omega)
    obtain ⟨kept,safe⟩ := chosen.shielded control grants (live.visits control) holds initial
    exact Hosted.Watch.trans safe (ih state valid (spent.funded funds) (allowed.2 _ _ one) kept safe.1 more)

theorem Certificate.protectedBytes (c : Certificate src p entry) (control : Hosted.Control p c.names)
    (grants : Hosted.permissions p c.names) (typed : Inputs p.records c.root.decl args)
    (store : Valid p.records tags w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Hosted.Protected p.records c.root args w.memory v.memory := by
  have first : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  have start : Forest c policy c.root args (Execution.start c.root args banks) :=
    .active ⟨first,first.enter,⟨_,.root,.entry⟩⟩
  intro view valid
  let k : Hosted.Watch p.records := ⟨view,Hosted.offers p.records c.root args view.region⟩
  have held := Hosted.startShield (k := k) typed.arity (Hosted.has_rights grants first.proc) (fun _ h => h)
  exact protectedRun start control grants answers accounted store (by
    change Asset.capacity.frame (entrySlots _ _) + _ + _ ≤ _
    rwa [Asset.entry]) allowed (.active held) valid ran

end Vive.Core.Reference.Ownership.Arena

