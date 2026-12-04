-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Action
import ViveProofs.Scheduling.Admission.Dynamic.Dispatch
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Alignment

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Serial (Known current resumed stop)

variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Machine.Frame} {cfg : RunOptions}

namespace Engine

variable {x : Memory × σ}

/-- Serial execution with per-launch admission yields a
    left-priority path through the projected worker tree.
    Its timing accounts for the calls replaced by a join. -/
theorem replay (local_ : e.Schedulable p) (ok : Serial.replayable p) (known : Known p f stack) (run : e.Passage p pol f stack x count (.returned tag slots) z) :
    ∃ k ≤ count, 4*count+1 ≤ 5*k ∧ e.ordered p cfg pol (current f stack x) k (stop tag slots z) := by
  induction count using Nat.strongRecOn generalizing f stack x tag slots z with
  | ind count ih =>
    rcases e.classify cfg pol x ok known with aligned | ⟨fork,launch⟩
    · cases run with
      | stop last => exact ⟨1,by omega,by omega,.next (aligned.scheduled last) .stop⟩
      | more one rest =>
        obtain ⟨k,le,pay,tail⟩ := ih _ (by omega) (keeps one known) rest
        exact ⟨k+1,by omega,by omega,.next (aligned.scheduled one) tail⟩
    have site := launch.found
    obtain ⟨_,rfl,more⟩ := run.continuing (y := e.consume f x) launch.serial
    obtain ⟨lp,rp,l,r,ls,rs,u,v,i,j,k,lf,rf,len,left,right,tail⟩ := parts site (fun h => (local_ h known.1 site).1) (fun h => (local_ h known.1 site).2) more
    obtain ⟨a,al,pa,L⟩ := ih i (by omega) (Known.entry lf) left
    obtain ⟨b,bl,pb,R⟩ := ih j (by omega) (Known.entry rf) right
    have after_ : Known p (resumed f fork l r ls rs) stack := known
    obtain ⟨c,cl,pc_,last⟩ := ih k (by omega) after_ tail
    exact ⟨a+b+(c+1)+1,by omega,by omega,.next (start site launch.accepts lf rf) (Serial.collected L R last)⟩

end Engine

/-- Serial execution with per-launch admission yields a
    left-priority path through the projected worker tree.
    Its timing accounts for the calls replaced by a join. -/
theorem replay (ok : Serial.replayable p) (known : Known p f stack) (run : Passage p pol f stack x count (.returned tag slots) z) :
    ∃ k ≤ count, 4*count+1 ≤ 5*k ∧ ordered p cfg pol (current f stack x) k (stop tag slots z) :=
  Engine.replay Engine.fixed_local ok known run

end ViveProofs.Scheduling.Admission.Dynamic
