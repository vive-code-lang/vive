-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Waits

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
variable {p : Checked} {f : Frame} {pol : RunPolicy} {poll : Poller σ} {x y : Store σ}

theorem waits_path (q : Request p f) (w : Waits (poll q.leaf q.values m) s t) :
    ∃ n, (engine poll).Path p pol f ks (m,b,s) n f ks (m,b,t) := by
  induction w with
  | start => exact ⟨0,.here⟩
  | @next u z pre visit ih =>
    obtain ⟨n,past⟩ := ih
    have move : (engine poll).Path p pol f ks (m,b,u) 1 f ks (m,b,z) := by
      refine .next ?_ .here
      exact (attempts q).mpr ⟨_,visit,rfl,rfl⟩
    exact ⟨_,past.append move⟩

theorem Queued.path (w : Queued p poll f m s t) : ∃ n, (engine poll).Path p pol f ks (m,b,s) n f ks (m,b,t) := by
  unfold Queued at w
  cases key : request? p f <;> rw [key] at w
  · cases w; exact ⟨0,.here⟩
  · exact waits_path _ w

private theorem answered (q : Request p f) (h : Settles (poll q.leaf q.values m) s out t) :
    ∃ k, (engine poll).Path p pol f stack (m,b,s) k (q.continue_ out) stack (out.mem,b,t) := by
  induction h with
  | reply go =>
    refine ⟨1,.next ?_ .here⟩
    exact (attempts q).mpr ⟨_,go,rfl,rfl⟩
  | wait hold _ ih =>
    obtain ⟨k,go⟩ := ih
    refine ⟨k+1,.next ?_ go⟩
    exact (attempts q).mpr ⟨_,hold,rfl,rfl⟩

theorem visits (one : Step p pol (settled poll) f ks x.1 x.2 (.next g tail y.1) y.2) :
    ∃ k, (engine poll).Path p pol f ks x k g tail y := by
  cases ask : request? p f
  · exact ⟨1,.next ((away ask).mpr one) .here⟩
  rename_i q
  obtain ⟨val,h,same,eq⟩ := (answer_iff q).mp one
  obtain ⟨m,b,t⟩ := y
  obtain ⟨rfl,rfl,mm⟩ := Next.next.inj eq
  cases mm; cases same
  exact answered q h

private theorem from_track {u v : Physical.Point σ} (path : Physical.Track p pol (settled poll) u v) :
    ∃ n, (engine poll).Path p pol u.frame u.stack (store u) n v.frame v.stack (store v) := by
  induction path with
  | root => exact ⟨0,.here⟩
  | @next x y _ go ih =>
    obtain ⟨_,start_⟩ := ih
    obtain ⟨_,tail⟩ := visits (x := store x) (y := store y) go
    exact ⟨_,start_.append tail⟩

theorem current_iff : Current p pol poll (point f stack x) g ks y ↔ ∃ n, (engine poll).Path p pol f stack x n g ks y := by
  constructor
  · rintro ⟨h,path,suffix⟩
    obtain ⟨_,prior⟩ := from_track path
    obtain ⟨_,tail⟩ := suffix.path (b := y.2.1) (pol := pol) (ks := ks)
    exact ⟨_,prior.append tail⟩
  · rintro ⟨_,run⟩
    exact Current.start.follow run

end ViveProofs.Scheduling.Admission.Dynamic.External
