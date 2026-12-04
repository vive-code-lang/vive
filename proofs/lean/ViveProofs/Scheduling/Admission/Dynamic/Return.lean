-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Replay

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Serial (Known current resumed final stop)

variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Machine.Frame} {cfg : RunOptions}

namespace Engine

variable {x : Memory × σ}

/-- Recover each completed dispatch, including its consumed
    decision and the calls on both sides of the collected join. -/
theorem reconstruct (ok : Serial.replayable p) (inside : Children p)
    (known : Known p f stack) (chain : e.ordered p cfg pol (current f stack x) count (final result_ z)) :
    ∃ k, count ≤ k ∧ 4*k+1 ≤ 5*count ∧ e.Passage p pol f stack x k result_ z := by
  induction count using Nat.strongRecOn generalizing f stack x result_ z with
  | ind count ih =>
    cases chain with
    | @next _ target n _ step tail =>
      rcases e.classify cfg pol x ok known with aligned | ⟨fork,launch⟩
      · obtain ⟨move,b,ran,rfl⟩ := aligned.mp step
        cases move with
        | stop s after_ =>
          obtain ⟨_,eq⟩ := Serial.finished tail
          cases eq
          exact ⟨1,by omega,by omega,.stop ran⟩
        | next =>
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) (keeps ran known) tail
          exact ⟨k+1,by omega,by omega,.more ran rest⟩
      obtain ⟨lp,rp,lf,rf,rfl⟩ := launch.workers step
      obtain ⟨i,j,k,l,r,ls,rs,u,v,size,left,right,rest⟩ := Serial.split tail
      obtain ⟨a,al,ap,one⟩ := ih i (by omega) (Known.entry lf) left
      obtain ⟨b,bl,bp,two⟩ := ih j (by omega) (Known.entry rf) right
      have seen : Known p (resumed f fork l r ls rs) stack := known
      obtain ⟨c,cl,cp,last⟩ := ih k (by omega) seen rest
      have lo : lp.decl.nativeLeaf.isNone := (inside known.1 launch.found).1 lf
      have ro : rp.decl.nativeLeaf.isNone := (inside known.1 launch.found).2 rf
      exact ⟨a+b+c+3,by omega,by omega,.more launch.serial (assemble launch.found lf lo rf ro one two last)⟩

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
