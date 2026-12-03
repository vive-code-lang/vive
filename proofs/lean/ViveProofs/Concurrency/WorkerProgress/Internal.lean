-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.WorkerProgress.Pause
import Vive.Core.Reference.Interleaving.Waiting.Certificate

/-! # Finding the first internal nonwaiting turn

    A selected protocol wait leaves both internal state and
    external host untouched. Each choice in the order can be
    checked against the same live task until one executes. -/
namespace ViveProofs.Concurrency.WorkerProgress
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open External (Session History)
open Blocking (Executes)
open Waiting (blocked)

variable {σ : Type} {e : Session σ} {d : Driver σ}
open Authority (Ready)
open Waiting (Deadlocked)

variable {id : Nat} {w : World} {t : Task} {plan : Authority.Plan e.program}

theorem internal (grants : Ready plan id w.protocols base q t) (wait : blocked e.cfg w.protocols t i) :
    Pause e d t w i host host := by
  have see : e.inspect i t w = .ok (t,w,none) := Waiting.blocked_hosted grants wait
  apply Pause.internal wait
  refine .step ?_ (Waiting.blocked_hosted grants wait) .empty
  intro _ _ _ seen _
  cases see.symm.trans seen

theorem executes (valid : External.Valid e t (w,host)) (free : External.closed e.program e.names)
    (enabled : blocked e.cfg w.protocols t i = false) : Executes e d i t w host := by
  cases valid.next i with
  | move seen => exact Blocking.internal seen enabled
  | request _ asked =>
    obtain ⟨_,_,_,_,⟨q,⟨n,mem,found⟩,native,_⟩,_⟩ := asked
    have missing := List.all_eq_true.mp free n mem
    rw [found] at missing
    cases h : q.decl.nativeLeaf <;> simp_all

theorem seek (grants : Ready plan id w.protocols base q t) (valid : External.Valid e t (w,host))
    (free : External.closed e.program e.names) (served : ∃ i ∈ order, blocked e.cfg w.protocols t i = false) :
    Served e d t w host order := by
  induction order with
  | nil => simp at served
  | cons i rest ih =>
    cases can : blocked e.cfg w.protocols t i
    · exact ⟨[],i,rest,host,rfl,.empty,executes valid free can⟩
    obtain ⟨j,mem,turn⟩ := served
    rcases List.mem_cons.mp mem with rfl | later
    · cases can.symm.trans turn
    obtain ⟨xs,k,ys,after,rfl,h,ready⟩ := ih ⟨j,later,turn⟩
    exact ⟨i::xs,k,ys,after,rfl,.step (internal grants can) h,ready⟩

theorem stock {t : Task} (start : Nat) (yes : ¬Deadlocked cfg g t) :
    ∃ i ∈ List.range' start (2^Waiting.depth t), blocked cfg g t i = false := by
  apply Classical.byContradiction
  intro none_
  apply yes
  apply (Waiting.deadlocked_iff start).mpr
  intro j bound
  cases h : blocked cfg g t (start+j)
  · exact (none_ ⟨_,List.mem_range'.mpr ⟨j,bound,by omega⟩,h⟩).elim
  · rfl

theorem fair (start : Nat) (yes : ¬Deadlocked cfg w.protocols t) (repeats : Waiting.Recurrent selector) :
    ∃ n, ∃ i ∈ Fairness.interval selector start n, blocked cfg w.protocols t i = false := by
  obtain ⟨i,_,can⟩ := stock 0 yes
  obtain ⟨k,eq⟩ := repeats (Waiting.depth t) start i
  refine ⟨k+1,selector (start+k),List.mem_map.mpr ⟨start+k,List.mem_range'.mpr ⟨k,by omega,by omega⟩,rfl⟩,?_⟩
  unfold blocked
  rwa [Waiting.same_turn t eq]

end ViveProofs.Concurrency.WorkerProgress
