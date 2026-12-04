-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Action
import ViveProofs.Scheduling.Admission.Dynamic.Dispatch
import ViveProofs.Concurrency.Serial.Replay

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions}

namespace Engine

variable {x : Memory × σ}

/-- Serial execution with per-launch admission yields a
    left-priority path through the projected worker tree.
    Its timing accounts for the calls replaced by a join. -/
theorem replay (local_ : e.Schedulable p) (ok : Serial.replayable p) (known : Known p f stack) (run : e.Passage p pol f stack x count (.returned tag slots) z) :
    ∃ k ≤ count, 4*count+1 ≤ 5*k ∧ e.ordered p cfg pol (current f stack x) k (stop tag slots z) := by
  induction count using Nat.strongRecOn generalizing f stack x tag slots z with
  | ind count ih =>
    cases pc : f.proc.code[f.pc]?
    · obtain ⟨_,_,one⟩ := run.started
      exact (missing pc one).elim
    rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with plain | ⟨y,n,rfl⟩
    · cases run with
      | stop last => exact ⟨1,by omega,by omega,.next (regular pc plain last) .stop⟩
      | more one rest =>
        obtain ⟨k,le,pay,tail⟩ := ih _ (by omega) (keeps one known) rest
        exact ⟨k+1,by omega,by omega,.next (regular pc plain one) tail⟩
    · obtain ⟨fork,site,check⟩ := Serial.replayable.fork ok known.1 pc
      cases pc.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
      obtain ⟨q,rfl,more⟩ := run.continuing (y := e.consume f x) (dispatch site check)
      cases on : e.accepts pol x f
      · simp only [on,Bool.false_eq_true,if_false] at more
        have now : Known p {f with pc := fork.unstarted} stack := known
        obtain ⟨k,le,bound,tail⟩ := ih _ (by omega) now more
        exact ⟨k+1,by omega,by omega,.next (declined site on) tail⟩
      · simp only [on,if_true] at more
        obtain ⟨lp,rp,l,r,ls,rs,u,v,i,j,k,lf,rf,len,left,right,tail⟩ := parts site (fun h => (local_ h known.1 site).1) (fun h => (local_ h known.1 site).2) more
        obtain ⟨a,al,pa,L⟩ := ih i (by omega) (Known.entry lf) left
        obtain ⟨b,bl,pb,R⟩ := ih j (by omega) (Known.entry rf) right
        have after_ : Known p (resumed f fork l r ls rs) stack := known
        obtain ⟨c,cl,pc_,last⟩ := ih k (by omega) after_ tail
        exact ⟨a+b+(c+1)+1,by omega,by omega,.next (start site on lf rf) (Serial.collected L R last)⟩

end Engine

/-- Serial execution with per-launch admission yields a
    left-priority path through the projected worker tree.
    Its timing accounts for the calls replaced by a join. -/
theorem replay (ok : Serial.replayable p) (known : Known p f stack) (run : Passage p pol f stack x count (.returned tag slots) z) :
    ∃ k ≤ count, 4*count+1 ≤ 5*k ∧ ordered p cfg pol (current f stack x) k (stop tag slots z) :=
  Engine.replay Engine.fixed_local ok known run

end ViveProofs.Scheduling.Admission.Dynamic
