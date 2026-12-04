-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Seek

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Serial (Known current resumed between secondSite)
open Interleaving (gather gather_right)

variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Machine.Frame} {cfg : RunOptions} {x : Memory × σ}

/-- A left-priority path that reaches a particular selected
    frame has a matching serial prefix, including the stack
    entries for the unfinished worker calls. -/
theorem recover (ok : Serial.replayable p) (inside : Children p) (known : Known p f stack)
    (run : Seeks (e.action p cfg pol) (current f stack x) count g z) :
    ∃ k, count ≤ k ∧ k ≤ 2*count ∧ e.Reaches p pol f stack x k g z := by
  induction count using Nat.strongRecOn generalizing f stack x with
  | ind count ih =>
    obtain ⟨_,chain,hit⟩ := run
    cases chain with
    | stop => cases Option.some.inj hit; exact ⟨0,by omega,by omega,_,.here⟩
    | @next _ target n _ step tail =>
      have more : Seeks (e.action p cfg pol) target n g z := ⟨_,tail,hit⟩
      rcases e.classify cfg pol x ok known with aligned | ⟨fork,launch⟩
      · obtain ⟨out,b,ran,rfl⟩ := aligned.mp step
        cases out with
        | stop => exact (Seeks.none_ more).elim
        | next =>
          obtain ⟨k,le,cost,path⟩ := ih n (by omega) (keeps ran known) more
          exact ⟨k+1,by omega,by omega,.before ran path⟩
      obtain ⟨lp,rp,lf,rf,rfl⟩ := launch.workers step
      have lo : lp.decl.nativeLeaf.isNone := (inside known.1 launch.found).1 lf
      have ro : rp.decl.nativeLeaf.isNone := (inside known.1 launch.found).2 rf
      obtain ⟨_,line⟩ := (ParallelReturn.site_calls _ _ _ launch.found).2.2.1
      cases more.portion with
      | left path =>
        obtain ⟨k,le,cost,there⟩ := ih _ (by omega) (Known.entry lf) path
        have first_ := enter_reaches (stack := stack) (arm := fork.left) (f := {f with pc := fork.leftPC}) line lf lo there
        exact ⟨k+2,by omega,by omega,.before launch.serial first_⟩
      | @right i j tag ls middle time done path =>
        obtain ⟨k,le,cost,prior⟩ := reconstruct ok inside (Known.entry lf) done
        obtain ⟨q,le',cost',there⟩ := ih j (by omega) (Known.entry rf) path
        obtain ⟨_,line'⟩ := secondSite launch.found tag ls
        have copy_ : gather (between f fork tag ls).slots fork.right = gather f.slots fork.right := gather_right fork f.slots ls
        rw [←copy_] at there
        obtain ⟨_,rest⟩ := enter_reaches (stack := stack) (arm := fork.right) line' rf ro there
        have next_ := path_composed (arm := fork.left) (f := {f with pc := fork.leftPC}) line lf lo prior rest
        exact ⟨k+(q+1)+2,by omega,by omega,_,.next launch.serial next_⟩
      | resumed len left right back =>
        obtain ⟨a,al,ap,one⟩ := reconstruct ok inside (Known.entry lf) left
        obtain ⟨b,bl,bp,two⟩ := reconstruct ok inside (Known.entry rf) right
        have after_ (l r ls rs) : Known p (resumed f fork l r ls rs) stack := known
        obtain ⟨c,cl,cp,_,last⟩ := ih _ (by omega) (after_ ..) back
        exact ⟨a+b+c+3,by omega,by omega,_,.next launch.serial (restored_path launch.found lf lo rf ro one two last)⟩

theorem seeks_iff (ok : Serial.replayable p) (ready : WorkersReady p) (goal : Exposed p g) (known : Known p f stack) :
    (∃ k, e.Reaches p pol f stack x k g z) ↔ ∃ k, Seeks (e.action p cfg pol) (current f stack x) k g z := by
  constructor
  · rintro ⟨k,go⟩
    obtain ⟨i,_,_,found⟩ := seek (cfg := cfg) ok ready goal known go
    exact ⟨i,found⟩
  · rintro ⟨k,go⟩
    obtain ⟨i,_,_,found⟩ := recover ok ready.children known go
    exact ⟨i,found⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
