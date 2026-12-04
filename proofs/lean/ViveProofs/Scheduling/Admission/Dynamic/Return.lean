-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Replay
import ViveProofs.Concurrency.Serial.Return

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions}

private theorem equal (s : pulse act x y) (r : pulse act x z) : y = z := Prod.ext (s.unique r).1 (s.unique r).2

private theorem unlift {x : State} (pc : f.proc.code[f.pc]? = some ins) (plain : Interference.direct ins)
    (h : pulse (action p cfg pol) (current f stack x) v) :
    ∃ out b, Transition p pol f stack x.1 x.2 out b ∧ v = (Confluence.body out,Confluence.memory out,b) := by
  obtain ⟨move,rest⟩ := lower h
  rw [Interference.agrees (a := ⟨f,stack⟩) pc plain] at move
  dsimp only [current] at move
  cases go : Machine.advance p (mode pol f x.2) f stack x.1 <;> rw [go] at move
  · contradiction
  obtain ⟨a,b⟩ := Prod.mk.inj (Except.ok.inj move)
  exact ⟨_,_,⟨go,rest⟩,Prod.ext a.symm (Prod.ext b.symm rfl)⟩

/-- Recover each completed dispatch, including its consumed
    decision and the calls on both sides of the collected join. -/
theorem reconstruct (ok : Serial.replayable p) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (known : Known p f stack) (chain : ordered p cfg pol (current f stack x) count (final result_ z)) :
    ∃ k, count ≤ k ∧ 4*k+1 ≤ 5*count ∧ Passage p pol f stack x k result_ z := by
  induction count using Nat.strongRecOn generalizing f stack x result_ z with
  | ind count ih =>
    cases chain with
    | @next _ target n _ step tail =>
      obtain ⟨go,_⟩ := lower step
      cases pc : f.proc.code[f.pc]?
      · simp [Interference.advance,pc,Machine.advance,Except.map,bind,Except.bind,throw,current] at go
      rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with simple | ⟨y,u,rfl⟩
      · obtain ⟨move,b,ran,rfl⟩ := unlift pc simple step
        cases move with
        | stop s after_ =>
          obtain ⟨_,eq⟩ := Serial.finished tail
          cases eq
          exact ⟨1,by omega,by omega,.stop ran⟩
        | next =>
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) (known.next ran.1) tail
          exact ⟨k+1,by omega,by omega,.more ran rest⟩
      · obtain ⟨site,at_,guard⟩ := Serial.replayable.fork ok known.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ at_).2.1
        have send := dispatch (p := p) (pol := pol) (ks := stack) (x := x) at_ guard
        cases launch_ : accepts pol x f
        · rw [equal step (declined at_ launch_)] at tail
          have ready : Known p {f with pc := site.unstarted} stack := known
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) ready tail
          simp only [launch_,Bool.false_eq_true,if_false] at send
          exact ⟨k+1,by omega,by omega,.more send rest⟩
        · obtain ⟨lp,rp,lf,rf⟩ := Serial.arms_found at_ launch_ go
          rw [equal step (start at_ launch_ lf rf)] at tail
          obtain ⟨i,j,k,l,r,ls,rs,u,v,size,left,right,rest⟩ := Serial.split tail
          obtain ⟨a,al,ap,one⟩ := ih i (by omega) (Known.entry lf) left
          obtain ⟨b,bl,bp,two⟩ := ih j (by omega) (Known.entry rf) right
          have seen : Known p (resumed f site l r ls rs) stack := known
          obtain ⟨c,cl,cp,last⟩ := ih k (by omega) seen rest
          simp only [launch_,if_true] at send
          have lo : lp.decl.nativeLeaf.isNone := by simpa using Serial.local_worker closed lf
          have ro : rp.decl.nativeLeaf.isNone := by simpa using Serial.local_worker closed rf
          exact ⟨a+b+c+3,by omega,by omega,.more send (assemble at_ lf lo rf ro one two last)⟩

end ViveProofs.Scheduling.Admission.Dynamic
