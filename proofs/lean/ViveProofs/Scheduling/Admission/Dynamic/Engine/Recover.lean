-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Seek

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
      cases pc : f.proc.code[f.pc]?
      · exact (missing_move pc step).elim
      rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with simple | ⟨_,_,rfl⟩
      · obtain ⟨out,b,ran,rfl⟩ := (plain pc simple).mp step
        cases out with
        | stop => exact (Seeks.none_ more).elim
        | next =>
          obtain ⟨k,le,cost,path⟩ := ih n (by omega) (keeps ran known) more
          exact ⟨k+1,by omega,by omega,.before ran path⟩
      obtain ⟨go,_⟩ := lower (a := ⟨f,stack⟩) (ordinary pc) step
      obtain ⟨site,place,guard⟩ := Serial.replayable.fork ok known.1 pc
      cases pc.symm.trans (ParallelReturn.site_calls _ _ _ place).2.1
      have send := dispatch (e := e) (p := p) (pol := pol) (ks := stack) (x := x) place guard
      cases launch_ : e.accepts pol x f
      · rw [same_next step (declined place launch_)] at more
        have ready : Known p {f with pc := site.unstarted} stack := known
        obtain ⟨k,le,cost,next_⟩ := ih n (by omega) ready more
        simp only [launch_,Bool.false_eq_true,if_false] at send
        exact ⟨k+1,by omega,by omega,.before send next_⟩
      simp only [launch_,if_true] at send
      obtain ⟨lp,rp,lf,rf⟩ := Serial.arms_found place launch_ go
      have lo : lp.decl.nativeLeaf.isNone := (inside known.1 place).1 lf
      have ro : rp.decl.nativeLeaf.isNone := (inside known.1 place).2 rf
      rw [same_next step (start place launch_ lf rf)] at more
      obtain ⟨_,line⟩ := (ParallelReturn.site_calls _ _ _ place).2.2.1
      cases more.portion with
      | left path =>
        obtain ⟨k,le,cost,there⟩ := ih _ (by omega) (Known.entry lf) path
        have first_ := enter_reaches (stack := stack) (arm := site.left) (f := {f with pc := site.leftPC}) line lf lo there
        exact ⟨k+2,by omega,by omega,.before send first_⟩
      | @right i j tag ls middle time done path =>
        obtain ⟨k,le,cost,prior⟩ := reconstruct ok inside (Known.entry lf) done
        obtain ⟨q,le',cost',there⟩ := ih j (by omega) (Known.entry rf) path
        obtain ⟨_,line'⟩ := secondSite place tag ls
        have copy_ : gather (between f site tag ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
        rw [←copy_] at there
        obtain ⟨_,rest⟩ := enter_reaches (stack := stack) (arm := site.right) line' rf ro there
        have next_ := path_composed (arm := site.left) (f := {f with pc := site.leftPC}) line lf lo prior rest
        exact ⟨k+(q+1)+2,by omega,by omega,_,.next send next_⟩
      | resumed len left right back =>
        obtain ⟨a,al,ap,one⟩ := reconstruct ok inside (Known.entry lf) left
        obtain ⟨b,bl,bp,two⟩ := reconstruct ok inside (Known.entry rf) right
        have after_ (l r ls rs) : Known p (resumed f site l r ls rs) stack := known
        obtain ⟨c,cl,cp,_,last⟩ := ih _ (by omega) (after_ ..) back
        exact ⟨a+b+c+3,by omega,by omega,_,.next send (restored_path place lf lo rf ro one two last)⟩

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
