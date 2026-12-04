-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Path
import ViveProofs.Scheduling.Admission.Dynamic.External.Tick
import ViveProofs.Scheduling.Admission.Dynamic.Segment

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
variable {p : Checked} {f : Frame} {pol : RunPolicy} {poll : Poller σ} {x y : Store σ}

/-- The host states before and after any finite sequence of
    pending replies to a single, already prepared request. -/
inductive Waits (send : σ → Result (Option Effect × σ)) (s : σ) : σ → Prop where
  | start : Waits send s s
  | next (earlier : Waits send s t) (wait : send t = .ok (none,u)) : Waits send s u

theorem Waits.then_ (h : Waits q s t) (next : Settles q t r z) : Settles q s r z := by
  induction h with
  | start => exact next
  | next _ wait ih => exact ih (.wait wait next)

def Queued (p : Checked) (poll : Poller σ) (f : Frame) (m : Memory) (s t : σ) :=
  match request? p f with
  | none => s = t
  | some q => Waits (poll q.leaf q.values m) s t

theorem Queued.same : Queued p poll f m h h := by
  unfold Queued
  cases request? p f
  · rfl
  · exact .start

theorem queued (q : Request p f) : Queued p poll f m s t ↔ Waits (poll q.leaf q.values m) s t := by
  rw [Queued,q.selected]

def point (f : Frame) (ks : List Continuation) (x : Store σ) : Physical.Point σ := ⟨f,ks,x.1,x.2⟩
def store (x : Physical.Point σ) := (x.memory,x.host)

/-- At the end of a polling prefix the completed requests
    have been contracted into atomic source steps. The active
    request may already have been polled several times. -/
def Current (p : Checked) (pol : RunPolicy) (poll : Poller σ) (begin_ : Physical.Point σ)
    (f : Frame) (ks : List Continuation) (z : Store σ) :=
  ∃ h, Physical.Track p pol (settled poll) begin_ (point f ks (z.1,z.2.1,h)) ∧ Queued p poll f z.1 h z.2.2

theorem Current.start : Current p pol poll (point f ks x) f ks x := ⟨x.2.2,.root,.same⟩

theorem Current.step (here : Current p pol poll initial_ f ks x) (go : Attempt p pol poll f ks x.1 x.2 (.next g tail y.1) y.2) :
    Current p pol poll initial_ g tail y := by
  obtain ⟨h,path,rest⟩ := here
  cases found : request? p f with
  | none =>
    simp only [Queued,found] at rest
    subst h
    exact ⟨y.2.2,.next path ((away found).mp go),.same⟩
  | some q =>
    obtain ⟨val,tick,same,edge⟩ := (attempts q).mp go
    have wait := (queued q).mp rest
    cases val with
    | some out =>
      refine ⟨y.2.2,.next path ?_,.same⟩
      exact (answer_iff q).mpr ⟨out,wait.then_ (.reply tick),same,edge⟩
    | none =>
      obtain ⟨n,r,z⟩ := y
      obtain ⟨rfl,rfl,mem⟩ := Next.next.inj edge
      cases mem; cases same
      exact ⟨h,path,(queued q).mpr (.next wait tick)⟩

theorem Current.follow (here : Current p pol poll initial_ f ks x) (route : (engine poll).Path p pol f ks x n g tail y) :
    Current p pol poll initial_ g tail y := by
  induction route with
  | here => exact here
  | next one _ ih => exact ih (here.step one)

end ViveProofs.Scheduling.Admission.Dynamic.External
