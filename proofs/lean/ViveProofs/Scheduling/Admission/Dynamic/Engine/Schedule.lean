-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Resume
import ViveProofs.Scheduling.Admission.Dynamic.Return

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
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
variable {cfg : RunOptions} {x : Memory × σ}

/-- Reach an outer active instruction by a left-priority
    scheduled prefix after completing both children of each
    intervening join. The target lies outside all arms. -/
theorem schedule (ok : Serial.replayable p) (local_ : e.Schedulable p) (goal : Located p g)
    (known : Known p f stack) (run : e.Path p pol f stack x count g final_ z) :
    ∃ k ≤ count, 4*count ≤ 5*k ∧ e.ordered p cfg pol (current f stack x) k (current g final_ z) := by
  induction count using Nat.strongRecOn generalizing f stack x with
  | ind count ih =>
    cases count with
    | zero => cases run; exact ⟨0,by omega,by omega,.stop⟩
    | succ n =>
      cases pc : f.proc.code[f.pc]?
      · obtain ⟨_,_,one⟩ := run.started
        exact (missing pc one).elim
      rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with plain | ⟨_,_,rfl⟩
      · cases run with
        | next one rest =>
          obtain ⟨k,le,pay,tail⟩ := ih _ (by omega) (keeps one known) rest
          exact ⟨k+1,by omega,by omega,.next (regular pc plain one) tail⟩
      · obtain ⟨fork,site,check⟩ := Serial.replayable.fork ok known.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
        have more := run.continued (y := e.consume f x) (dispatch site check)
        cases on : e.accepts pol x f
        · simp only [on,Bool.false_eq_true,if_false] at more
          have now : Known p {f with pc := fork.unstarted} stack := known
          obtain ⟨k,le,bound,tail⟩ := ih _ (by omega) now more
          exact ⟨k+1,by omega,by omega,.next (declined site on) tail⟩
        · simp only [on,if_true] at more
          obtain ⟨lo,ro⟩ := goal known.1 site
          obtain ⟨lp,rp,l,r,ls,rs,u,v,i,j,k,lf,rf,len,left,right,tail⟩ :=
            divided site (fun h => (local_ h known.1 site).1) (fun h => (local_ h known.1 site).2) lo ro more
          obtain ⟨a,al,pa,L⟩ := replay (cfg := cfg) local_ ok (Known.entry lf) left
          obtain ⟨b,bl,pb,R⟩ := replay (cfg := cfg) local_ ok (Known.entry rf) right
          have after_ : Known p (resumed f fork l r ls rs) stack := known
          obtain ⟨c,cl,pc_,last⟩ := ih k (by omega) after_ tail
          exact ⟨a+b+(c+1)+1,by omega,by omega,.next (start site on lf rf) (Serial.collected L R last)⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
