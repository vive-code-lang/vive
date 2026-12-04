-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Tick
import ViveProofs.Scheduling.Admission.Dynamic.External.Serial

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
variable {f : Frame} {p : Checked} {pol : RunPolicy} {poll : Poller σ} {x z : Store σ}

private theorem delay (q : Request p f) (go : poll q.leaf q.values m host = .ok (none,next))
    (tail : Run p pol (settled poll) f ks (m,b,next) n result_ z) :
    Run p pol (settled poll) f ks (m,b,host) n result_ z := by
  cases tail with
  | stop last =>
    obtain ⟨_,_,_,bad⟩ := (answer_iff q).mp last
    cases bad
  | more one rest =>
    obtain ⟨val,wait,bit,eq⟩ := (answer_iff q).mp one
    exact .more ((answer_iff q).mpr ⟨val,.wait go wait,bit,eq⟩) rest

/-- Removing waits contracts each native operation to a single
    effect while preserving its response and the host state. -/
theorem compress (run : Polled p pol poll f ks x count result_ z) :
    ∃ k ≤ count, Run p pol (settled poll) f ks x k result_ z := by
  induction run with
  | @stop f _ _ _ _ last =>
    cases h : request? p f with
    | none => exact ⟨1,by omega,.stop ((away h).mp last)⟩
    | some q => obtain ⟨v,_,_,bad⟩ := (attempts q).mp last; cases v <;> cases bad
  | @more f ks g rest n tag z x y step tail ih =>
    obtain ⟨k,le,run⟩ := ih
    cases h : request? p f with
    | none => exact ⟨k+1,by omega,.more ((away h).mp step) run⟩
    | some q =>
      obtain ⟨v,sent,bit,eq⟩ := (attempts q).mp step
      cases v with
      | some val => exact ⟨k+1,by omega,.more ((answer_iff q).mpr ⟨_,.reply sent,bit,eq⟩) run⟩
      | none =>
        obtain ⟨m,b,t⟩ := x
        obtain ⟨u,r,l⟩ := y
        obtain ⟨rfl,rfl,mem⟩ := Next.next.inj eq
        cases mem; cases bit
        exact ⟨k,by omega,delay q sent run⟩

private theorem await_ (q : Request p f) (done : Settles (poll q.leaf q.values m) host val after_)
    (tail : Polled p pol poll (q.continue_ val) ks (val.mem,b,after_) n result_ z) :
    ∃ k, n < k ∧ Polled p pol poll f ks (m,b,host) k result_ z := by
  induction done with
  | reply sent =>
    refine ⟨n+1,by omega,.more ?_ tail⟩
    exact (attempts q).mpr ⟨_,sent,rfl,rfl⟩
  | wait hold _ ih =>
    obtain ⟨i,le,next⟩ := ih tail
    refine ⟨i+1,by omega,.more ?_ next⟩
    exact (attempts q).mpr ⟨_,hold,rfl,rfl⟩

theorem expand (run : Run p pol (settled poll) f ks x count result_ z) :
    ∃ k, count ≤ k ∧ Polled p pol poll f ks x k result_ z := by
  induction run with
  | @stop f _ _ _ _ last =>
    cases h : request? p f with
    | none => exact ⟨1,by omega,.stop ((away h).mpr last)⟩
    | some q => obtain ⟨_,_,_,bad⟩ := (answer_iff q).mp last; cases bad
  | @more f ks g rest n tag z x y step tail ih =>
    obtain ⟨k,le,run⟩ := ih
    cases h : request? p f with
    | none => exact ⟨k+1,by omega,.more ((away h).mpr step) run⟩
    | some q =>
      obtain ⟨v,sent,bit,eq⟩ := (answer_iff q).mp step
      obtain ⟨m,b,t⟩ := x
      obtain ⟨u,r,l⟩ := y
      obtain ⟨rfl,rfl,mem⟩ := Next.next.inj eq
      cases mem; cases bit
      obtain ⟨i,lt,all⟩ := await_ q sent run
      exact ⟨i,by omega,all⟩

theorem polled_iff : (∃ n, Polled p pol poll f ks x n result_ z) ↔ ∃ n, Run p pol (settled poll) f ks x n result_ z := by
  constructor
  · rintro ⟨_,r⟩
    obtain ⟨k,_,done⟩ := compress r
    exact ⟨k,done⟩
  · rintro ⟨_,r⟩
    obtain ⟨k,_,done⟩ := expand r
    exact ⟨k,done⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
