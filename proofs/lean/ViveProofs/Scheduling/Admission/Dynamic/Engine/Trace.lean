-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Schedule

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

theorem same_next (s : pulse op state_ y) (r : pulse op state_ z) : y = z :=
  Prod.ext (s.unique r).1 (s.unique r).2

/-- A scheduled path ending at a single active worker has
    completed every intervening join. Its exact frame and
    continuation stack occur on a serial prefix. -/
theorem trace (ok : Serial.replayable p) (inside : Children p) (known : Known p f stack)
    (chain : e.ordered p cfg pol (current f stack x) count (current g final_ z)) :
    ∃ k, count ≤ k ∧ 4*k ≤ 5*count ∧ e.Path p pol f stack x k g final_ z := by
  induction count using Nat.strongRecOn generalizing f stack x with
  | ind count ih =>
    cases chain with
    | stop => exact ⟨0,by omega,by omega,.here⟩
    | @next _ target n _ step tail =>
      cases pc : f.proc.code[f.pc]?
      · exact (missing_move pc step).elim
      rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with simple | ⟨_,_,rfl⟩
      · obtain ⟨move,b,ran,rfl⟩ := (plain pc simple).mp step
        cases move with
        | stop =>
          obtain ⟨_,eq⟩ := Serial.finished tail
          cases eq
        | next =>
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) (keeps ran known) tail
          exact ⟨k+1,by omega,by omega,.next ran rest⟩
      · obtain ⟨go,_⟩ := lower (a := ⟨f,stack⟩) (ordinary pc) step
        obtain ⟨site,at_,guard⟩ := Serial.replayable.fork ok known.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ at_).2.1
        have send := dispatch (e := e) (p := p) (pol := pol) (ks := stack) (x := x) at_ guard
        cases launch_ : e.accepts pol x f
        · rw [same_next step (declined at_ launch_)] at tail
          have ready : Known p {f with pc := site.unstarted} stack := known
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) ready tail
          simp only [launch_,Bool.false_eq_true,if_false] at send
          exact ⟨k+1,by omega,by omega,.next send rest⟩
        · obtain ⟨lp,rp,lf,rf⟩ := Serial.arms_found at_ launch_ go
          rw [same_next step (start at_ launch_ lf rf)] at tail
          obtain ⟨i,j,k,l,r,ls,rs,u,v,size,left,right,rest⟩ := Serial.split_index tail
          obtain ⟨a,al,ap,one⟩ := reconstruct ok inside (Known.entry lf) left
          obtain ⟨b,bl,bp,two⟩ := reconstruct ok inside (Known.entry rf) right
          have seen : Known p (resumed f site l r ls rs) stack := known
          obtain ⟨c,cl,cp,last⟩ := ih k (by omega) seen rest
          simp only [launch_,if_true] at send
          have lo : lp.decl.nativeLeaf.isNone := (inside known.1 at_).1 lf
          have ro : rp.decl.nativeLeaf.isNone := (inside known.1 at_).2 rf
          exact ⟨a+b+c+3,by omega,by omega,.next send (restored_path at_ lf lo rf ro one two last)⟩

theorem path_iff (ok : Serial.replayable p) (inside : Children p) (known : Known p f stack) (loc : Located p g) :
    (∃ k, e.Path p pol f stack x k g final_ z) ↔ ∃ k, e.ordered p cfg pol (current f stack x) k (current g final_ z) := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨k,_,_,go⟩ := schedule (cfg := cfg) ok (fun _ => inside) loc known run
    exact ⟨k,go⟩
  · rintro ⟨_,run⟩
    obtain ⟨k,_,_,go⟩ := trace ok inside known run
    exact ⟨k,go⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
