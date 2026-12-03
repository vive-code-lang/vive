-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Active
import ViveProofs.Scheduling.Admission.Host
import Vive.Compiler.Correspondence.Tasks.History.Visit

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation Task World)
open Interleaving
open Vive.Compiler.Correspondence.Scheduling (Branch turn phase forms)
open Vive.Compiler.Correspondence.Tasks.History (Stamp stamp child)

namespace Mask

/-- The actual choice on each encountered gate is recorded by
    its transition to either a pair of workers or a single parent. -/
def compatible (ds : Mask) (policy : RunPolicy) (s : Stamp) :=
  match s.before with
  | .active a => gate a → issued s.after = (!ds.rejects a.frame.proc a.frame.pc && launch policy a true)
  | _ => True

variable {ds : Mask} {driver : Hosted.Driver σ}

private theorem frame_step (ok : Closed p)
    (fits : ds.compatible policy ⟨addr,.active a,t,w,v⟩)
    (run : Hosted.select driver p cfg policy vote a (w,h) = .ok (t,v,z)) :
    Scheduler.active (ds.graph p) cfg policy (ds.leaf a) w = .ok (ds.task t,v) ∧ z = h := by
  rw [Admission.select ok] at run
  cases got : Scheduler.active p cfg (adjust policy a (vote a)) a w with
  | error => rw [got] at run; contradiction
  | ok value =>
    obtain ⟨t',v'⟩ := value
    rw [got] at run
    cases run
    refine ⟨?_,rfl⟩
    have choice : ds.matchesVote policy a (vote a) := fun yes => (atGate yes got).symm.trans (fits yes)
    rw [active ds choice,got]
    rfl

@[simp] theorem phase_eq (ds : Mask) (t : Task) : phase (ds.task t) = phase t := by cases t <;> rfl

def branch (ds : Mask) (b : Branch) : Branch :=
  ⟨ds.leaf b.parent,b.site,b.cut,b.side,ds.task b.sibling⟩

theorem place (ds : Mask) (b : Branch) (t : Task) : ds.task (b.place t) = (ds.branch b).place (ds.task t) := by
  obtain ⟨_,_,_,side,_⟩ := b
  cases side <;> rfl

private theorem direct (ready : ∀ side, turn tick l r ≠ .child side)
    (run : Scheduler.visit next₁ tick (w,h) (.joining a site c l r) = .ok (t,v,z)) :
    Scheduler.visit next₂ tick w (ds.task (.joining a site c l r)) = .ok (ds.task t,v) ∧ z = h := by
  obtain ⟨same,step_⟩ := ds.relabel.direct (next₂ := next₂) (z := w) ready run
  cases same
  exact ⟨step_,rfl⟩

/-- Replay the chosen visit at its original tick. The tree,
    returns, allocation records and shared world all correspond. -/
theorem step (closed : Closed p)
    (run : Hosted.step driver p cfg policy tick (w,h) s vote = .ok (t,v,z))
    (fits : ds.compatible policy (stamp addr tick s t w v)) :
    Scheduler.step (ds.graph p) cfg policy tick w (ds.task s) = .ok (ds.task t,v) ∧ z = h := by
  induction s generalizing tick t v addr with
  | active a => exact frame_step closed fits run
  | returned => cases run; exact ⟨rfl,rfl⟩
  | joining a site c l r lh rh =>
    cases take : turn tick l r with
    | child side =>
      cases side with
      | left =>
        obtain ⟨u,one,rfl⟩ := child (b := ⟨a,site,c,.left,r⟩) take run
        simp only [Branch.place,stamp,take] at fits
        obtain ⟨first,host⟩ := lh one fits
        exact ⟨ds.relabel.nest (c := ⟨a,site,c,.left,r⟩) take first,host⟩
      | right =>
        obtain ⟨u,one,rfl⟩ := child (b := ⟨a,site,c,.right,l⟩) take run
        simp only [Branch.place,stamp,take] at fits
        obtain ⟨first,host⟩ := rh one fits
        exact ⟨ds.relabel.nest (c := ⟨a,site,c,.right,l⟩) take first,host⟩
    | propagate | collect => exact direct (by simp [take]) run

end Mask

end ViveProofs.Scheduling.Admission
