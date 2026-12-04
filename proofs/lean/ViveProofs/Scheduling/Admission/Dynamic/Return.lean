-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Replay
import ViveProofs.Concurrency.Serial.Return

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

private theorem equal (s : pulse act initial_ y) (r : pulse act initial_ z) : y = z := Prod.ext (s.unique r).1 (s.unique r).2

/-- Recover each completed dispatch, including its consumed
    decision and the calls on both sides of the collected join. -/
theorem reconstruct (ok : Serial.replayable p) (inside : Children p)
    (known : Known p f stack) (chain : e.ordered p cfg pol (current f stack x) count (final result_ z)) :
    ∃ k, count ≤ k ∧ 4*k+1 ≤ 5*count ∧ e.Passage p pol f stack x k result_ z := by
  induction count using Nat.strongRecOn generalizing f stack x result_ z with
  | ind count ih =>
    cases chain with
    | @next _ target n _ step tail =>
      cases pc : f.proc.code[f.pc]?
      · exact (missing_move pc step).elim
      rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with simple | ⟨y,u,rfl⟩
      · obtain ⟨move,b,ran,rfl⟩ := (plain pc simple).mp step
        cases move with
        | stop s after_ =>
          obtain ⟨_,eq⟩ := Serial.finished tail
          cases eq
          exact ⟨1,by omega,by omega,.stop ran⟩
        | next =>
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) (keeps ran known) tail
          exact ⟨k+1,by omega,by omega,.more ran rest⟩
      · obtain ⟨go,_⟩ := lower (a := ⟨f,stack⟩) (ordinary pc) step
        obtain ⟨site,at_,guard⟩ := Serial.replayable.fork ok known.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ at_).2.1
        have send := dispatch (e := e) (p := p) (pol := pol) (ks := stack) (x := x) at_ guard
        cases launch_ : e.accepts pol x f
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
          have lo : lp.decl.nativeLeaf.isNone := (inside known.1 at_).1 lf
          have ro : rp.decl.nativeLeaf.isNone := (inside known.1 at_).2 rf
          exact ⟨a+b+c+3,by omega,by omega,.more send (assemble at_ lf lo rf ro one two last)⟩

theorem ordered_iff (ok : Serial.replayable p) (inside : Children p) (known : Known p f stack) :
    (∃ k, e.Passage p pol f stack x k (.returned tag slots) z) ↔
      ∃ k, e.ordered p cfg pol (current f stack x) k (stop tag slots z) := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨i,_,_,path⟩ := replay (cfg := cfg) (fun _ => inside) ok known run
    exact ⟨i,path⟩
  · rintro ⟨_,go⟩
    obtain ⟨i,_,_,path⟩ := reconstruct ok inside known go
    exact ⟨i,path⟩

end Engine

/-- Recover each completed dispatch, including its consumed
    decision and the calls on both sides of the collected join. -/
theorem reconstruct (ok : Serial.replayable p) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (known : Known p f stack) (chain : ordered p cfg pol (current f stack x) count (final result_ z)) :
    ∃ k, count ≤ k ∧ 4*k+1 ≤ 5*count ∧ Passage p pol f stack x k result_ z :=
  Engine.reconstruct (e := Engine.fixed) ok (fun _ _ => ⟨fun h => by simpa using Serial.local_worker closed h,
    fun h => by simpa using Serial.local_worker closed h⟩) known chain

end ViveProofs.Scheduling.Admission.Dynamic
