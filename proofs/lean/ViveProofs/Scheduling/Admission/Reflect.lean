-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Replay

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Interleaving
open Scheduler (Task World Activation)
open Vive.Compiler.Correspondence.Scheduling (Branch turn forms)
open Vive.Compiler.Correspondence.Tasks.History (child)

namespace Mask

variable {σ : Type} {ds : Mask} {f : Activation → World × σ → Result (Task × World × σ)}
  {g : Activation → World → Result (Task × World)}

private def Reflects (ds : Mask) (f : Activation → World × σ → Result (Task × World × σ))
    (g : Activation → World → Result (Task × World)) (s : Task) (tick : Nat) (w : World) (h : σ) :=
  ∀ {t v}, Scheduler.visit g tick w (ds.task s) = .ok (t,v) →
    ∃ original, Scheduler.visit f tick (w,h) s = .ok (original,v,h) ∧ ds.task original = t

private theorem nested {b : Branch} (choose : b.selected tick s) (r : Reflects ds f g s (tick/2) w h) :
    Reflects ds f g (b.place s) tick w h := by
  intro t v run
  have picked : (ds.branch b).selected tick (ds.task s) := by simpa [branch,Branch.selected,turn] using choose
  rw [place] at run
  obtain ⟨u,one,rfl⟩ := child picked run
  obtain ⟨x,first,eq⟩ := r one
  exact ⟨b.place x,by rw [b.visit choose,first]; rfl,by rw [place,eq]⟩

private theorem joined (ready : ∀ side, turn tick l r ≠ .child side) :
    Reflects ds f g (.joining a site c l r) tick w h := by
  intro t v run
  induction l using forms <;> induction r using forms
  all_goals try exact (ready _ rfl).elim
  all_goals simp only [active_eq,joining_eq,returned_eq,Scheduler.visit] at run ⊢
  all_goals first
    | (cases run; exact ⟨_,rfl,rfl⟩)
    | (obtain ⟨_,merge,done⟩ := Result.bind_ok run; cases done; rw [merge]; exact ⟨_,rfl,rfl⟩)

private theorem reflect {driver : Hosted.Driver σ} (local_ : Closed p) (s : Task) :
    Reflects ds (Hosted.select driver p cfg policy ds.admit) (Scheduler.active (ds.graph p) cfg policy) s tick w h := by
  induction s generalizing tick with
  | active a =>
    intro t v run
    change Scheduler.active (ds.graph p) cfg policy (ds.leaf a) w = _ at run
    rw [active ds (ds.assigned policy a)] at run
    cases got : Scheduler.active p cfg (adjust policy a (ds.admit a)) a w with
    | error => rw [got] at run; contradiction
    | ok pair_ =>
      obtain ⟨x,z⟩ := pair_
      rw [got] at run
      cases run
      exact ⟨x,by rw [Scheduler.visit,Admission.select local_,got]; rfl,rfl⟩
  | returned => intro _ _ run; cases run; exact ⟨_,rfl,rfl⟩
  | joining a site c l r ihL ihR =>
    cases pick : turn tick l r with
    | child side =>
      cases side with
      | left => exact nested (b := ⟨a,site,c,.left,r⟩) pick ihL
      | right => exact nested (b := ⟨a,site,c,.right,l⟩) pick ihR
    | collect | propagate => exact joined (by simp [pick])

/-- Choosing the mask's static decisions realizes the replay
    on the original host, with the same ticks and world. -/
theorem realize {driver : Hosted.Driver σ} (ok : Closed p)
    (run : Schedule.run (ds.graph p) cfg policy (ds.task start) w ticks = .ok (t,v)) :
    ∃ s, Hosted.run driver p cfg policy start (w,h) ticks (fun _ => ds.admit) = .ok (s,v,h) ∧ ds.task s = t := by
  induction ticks generalizing start w with
  | nil => cases run; exact ⟨_,rfl,rfl⟩
  | cons tick ticks ih =>
    obtain ⟨⟨u,z⟩,one,tail⟩ := Result.bind_ok run
    obtain ⟨orig,step_,rfl⟩ := reflect (driver := driver) (h := h) ok start one
    obtain ⟨s,ran,eq⟩ := ih tail
    change Hosted.step driver p cfg policy tick (w,h) start ds.admit = .ok (orig,z,h) at step_
    exact ⟨s,by rw [Hosted.run,step_]; exact ran,eq⟩

end Mask

end ViveProofs.Scheduling.Admission
