-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Resume
import ViveProofs.Scheduling.Admission.Dynamic.Return

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Serial (Known current resumed)

variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Machine.Frame} {cfg : RunOptions} {x : Memory × σ}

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
      rcases e.classify cfg pol x ok known with aligned | ⟨fork,launch⟩
      · cases run with
        | next one rest =>
          obtain ⟨k,le,pay,tail⟩ := ih _ (by omega) (keeps one known) rest
          exact ⟨k+1,by omega,by omega,.next (aligned.scheduled one) tail⟩
      have site := launch.found
      have more := run.continued (y := e.consume f x) launch.serial
      obtain ⟨lo,ro⟩ := goal known.1 site
      obtain ⟨lp,rp,l,r,ls,rs,u,v,i,j,k,lf,rf,len,left,right,tail⟩ :=
        divided site (fun h => (local_ h known.1 site).1) (fun h => (local_ h known.1 site).2) lo ro more
      obtain ⟨a,al,pa,L⟩ := replay (cfg := cfg) local_ ok (Known.entry lf) left
      obtain ⟨b,bl,pb,R⟩ := replay (cfg := cfg) local_ ok (Known.entry rf) right
      have after_ : Known p (resumed f fork l r ls rs) stack := known
      obtain ⟨c,cl,pc_,last⟩ := ih k (by omega) after_ tail
      exact ⟨a+b+(c+1)+1,by omega,by omega,.next (start site launch.accepts lf rf) (Serial.collected L R last)⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
