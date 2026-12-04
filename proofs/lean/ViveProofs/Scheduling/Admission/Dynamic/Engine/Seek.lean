-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Portions
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Paused
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Exposed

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
open Interleaving (gather_right)
open Serial (between secondSite merged)
open Provider.Replay (Request)

/-- An exposed instruction is observable in either
    unfinished arm, or after both arms have returned. -/
theorem seek (ok : Serial.replayable p) (ready : WorkersReady p) (goal : Exposed p g)
    (known : Known p f stack) (run : e.Reaches p pol f stack x count g z) :
    ∃ k ≤ count, count ≤ 2*k ∧ Seeks (e.action p cfg pol) (current f stack x) k g z := by
  have loc : e.Schedulable p := fun _ => ready.children
  induction count using Nat.strongRecOn generalizing f stack x with
  | ind count ih =>
    obtain ⟨_,path⟩ := run
    cases count with
    | zero => cases path; exact ⟨0,by omega,by omega,.here rfl⟩
    | succ n =>
      cases pc : f.proc.code[f.pc]?
      · obtain ⟨_,_,one⟩ := path.started
        exact (missing pc one).elim
      rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with plain | ⟨_,_,rfl⟩
      · cases path with
        | next one rest =>
          obtain ⟨k,le,pay,tail⟩ := ih _ (by omega) (keeps one known) ⟨_,rest⟩
          exact ⟨k+1,by omega,by omega,.before (regular pc plain one) tail⟩
      · obtain ⟨fork,site,check⟩ := Serial.replayable.fork ok known.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
        have more := path.continued (y := e.consume f x) (dispatch site check)
        cases on : e.accepts pol x f
        · simp only [on,Bool.false_eq_true,if_false] at more
          have now : Known p {f with pc := fork.unstarted} stack := known
          obtain ⟨k,le,bound,tail⟩ := ih _ (by omega) now ⟨_,more⟩
          exact ⟨k+1,by omega,by omega,.before (declined site on) tail⟩
        simp only [on,if_true] at more
        obtain ⟨⟨lp,lf,lo⟩,⟨rp,rf,ro⟩⟩ := ready known.1 site
        have launch := start (cfg := cfg) (stack := stack) site on lf rf
        obtain ⟨_,line⟩ := (ParallelReturn.site_calls _ _ _ site).2.2.1
        rcases pending_call (arm := fork.left) (f := {f with pc := fork.leftPC}) line lf lo (Exposed.left goal known.1 site) more with partial_ | done
        · obtain ⟨i,len,part⟩ := partial_
          obtain ⟨k,le,bound,run⟩ := ih i (by omega) (Known.entry lf) part
          exact ⟨k+1,by omega,by omega,.before launch run.left⟩
        obtain ⟨i,j,l,ls,u,len,L,rest⟩ := done
        obtain ⟨a,le,pay,left⟩ := replay (cfg := cfg) loc ok (Known.entry lf) L
        change e.Path p pol (between f fork l ls) stack u j g _ z at rest
        obtain ⟨_,line⟩ := secondSite site l ls
        have copy_ : gather (between f fork l ls).slots fork.right = gather f.slots fork.right := gather_right fork f.slots ls
        rcases pending_call (arm := fork.right) line rf ro (Exposed.right goal known.1 site) rest with partial_ | done
        · obtain ⟨k,size,part⟩ := partial_
          rw [copy_] at part
          obtain ⟨b,lt,cost,right⟩ := ih k (by omega) (Known.entry rf) part
          exact ⟨a+b+1,by omega,by omega,.before launch (.right left right)⟩
        obtain ⟨k,t,r,rs,v,len',R,tail⟩ := done
        rw [copy_] at R
        rw [merged] at tail
        obtain ⟨b,bl,bp,right⟩ := replay (cfg := cfg) loc ok (Known.entry rf) R
        have after_ : Known p (resumed f fork l r ls rs) stack := known
        obtain ⟨c,cl,cp,last⟩ := ih t (by omega) after_ ⟨_,tail⟩
        exact ⟨a+b+(c+1)+1,by omega,by omega,.before launch (.collected left right last)⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
