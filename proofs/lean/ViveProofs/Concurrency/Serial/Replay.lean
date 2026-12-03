-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Order

/-! A successful serial execution gives a complete left-priority path
    in the projected scheduler. Each fork replaces its two call
    instructions with a single collection. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine

theorem ordinary {f : Frame} (ok : legal f.proc f.pc) (site : f.proc.code[f.pc]? = some ins) :
    direct ins ∨ ∃ y n, ins = .step .joinStart y n := by
  unfold direct
  split
  · exact .inr ⟨_,_,rfl⟩
  · simp [legal,site] at ok
  · exact .inl rfl

theorem replay (ok : replayable p) (before : Known p f stack) (run : exec p policy fuel f stack m = .ok (result_,z)) :
    ∃ k ≤ fuel, ordered p cfg policy (current f stack m) k (final result_ z) := by
  induction fuel using Nat.strongRecOn generalizing f stack m result_ z with
  | ind n ih =>
    cases n with
    | zero => contradiction
    | succ fuel =>
      cases pc : f.proc.code[f.pc]?
      · simp [exec,advance,pc,bind,Except.bind,throw] at run
      rcases ordinary (replayable.site ok before.1 pc) pc with plain | ⟨y,n,rfl⟩
      · obtain ⟨u,moved,more⟩ := Result.bind_ok run
        have step := regular (cfg := cfg) pc plain moved
        cases u with
        | stop => cases more; exact ⟨1,by omega,.next step .stop⟩
        | next =>
          obtain ⟨k,le,then_⟩ := ih fuel (by omega) (before.next moved) more
          exact ⟨k+1,by omega,.next step then_⟩
      · obtain ⟨gate,site,guard⟩ := replayable.fork ok before.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
        rw [exec,ParallelReturn.site_dispatch p policy f site] at run
        change exec p policy fuel {f with pc := if policy.admitParallel then gate.leftPC else gate.unstarted} stack m = _ at run
        cases hit : enabled policy f
        · have refuse := (Bool.or_eq_false_iff.mp hit).1
          simp only [refuse,Bool.false_eq_true,if_false] at run
          have seen : Known p {f with pc := gate.unstarted} stack := before
          obtain ⟨k,le,old⟩ := ih fuel (by omega) seen run
          exact ⟨k+1,by omega,.next (deny site hit) old⟩
        · rw [Interleaving.serial_start guard hit] at run
          obtain ⟨lp,rp,l,r,ls,rs,m₁,m₂,i,j,k,lf,rf,len,left,right,more⟩ :=
            parts site (guarded.workers (Bool.and_eq_true_iff.mp ok).1 before.1 site) run
          obtain ⟨a,al,asc⟩ := ih i (by omega) (Known.entry lf) left
          obtain ⟨b,bl,bsc⟩ := ih j (by omega) (Known.entry rf) right
          have known : Known p (resumed f gate l r ls rs) stack := before
          obtain ⟨c,cl,csc⟩ := ih k (by omega) known more
          exact ⟨a+b+(c+1)+1,by omega,.next (launch site hit lf rf) (collected asc bsc csc)⟩

end ViveProofs.Concurrency.Serial
