-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Schedule

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Serial (Known current resumed)

variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Machine.Frame} {cfg : RunOptions} {x : Memory × σ}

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
      rcases e.classify cfg pol x ok known with aligned | ⟨fork,launch⟩
      · obtain ⟨move,b,ran,rfl⟩ := aligned.mp step
        cases move with
        | stop =>
          obtain ⟨_,eq⟩ := Serial.finished tail
          cases eq
        | next =>
          obtain ⟨k,le,cost,rest⟩ := ih n (by omega) (keeps ran known) tail
          exact ⟨k+1,by omega,by omega,.next ran rest⟩
      obtain ⟨lp,rp,lf,rf,rfl⟩ := launch.workers step
      obtain ⟨i,j,k,l,r,ls,rs,u,v,size,left,right,rest⟩ := Serial.split_index tail
      obtain ⟨a,al,ap,one⟩ := reconstruct ok inside (Known.entry lf) left
      obtain ⟨b,bl,bp,two⟩ := reconstruct ok inside (Known.entry rf) right
      have seen : Known p (resumed f fork l r ls rs) stack := known
      obtain ⟨c,cl,cp,last⟩ := ih k (by omega) seen rest
      have lo : lp.decl.nativeLeaf.isNone := (inside known.1 launch.found).1 lf
      have ro : rp.decl.nativeLeaf.isNone := (inside known.1 launch.found).2 rf
      exact ⟨a+b+c+3,by omega,by omega,.next launch.serial (restored_path launch.found lf lo rf ro one two last)⟩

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
