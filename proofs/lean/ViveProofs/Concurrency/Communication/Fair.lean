-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Order

/-! From one completion, any recurrent selector eventually reaches
    the same outcome. The proof counts productive instructions and
    permits arbitrarily many waits between consecutive instructions. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Vive.Compiler.Correspondence
open Interference (Source Chain)
open Interference.Full (Reached Stock)
open Waiting (Recurrent Deadlocked)

theorem Connection.step {c : Source} (conn : Connection c) (seen : Reached c (t,w)) (i : Nat) :
    ∃ u z, Scheduler.step c.graph c.cfg c.policy i w t = .ok (u,z) := by
  obtain ⟨ticks,ran⟩ := seen
  obtain ⟨_,_,next⟩ := conn.progress.stock (ticks++[i])
  unfold Source.run at ran
  rw [Schedule.run_append,ran] at next
  simp only [bind,Except.bind,Schedule.run] at next
  obtain ⟨⟨u,z⟩,moved,_⟩ := Result.bind_ok next
  exact ⟨u,z,moved⟩

private theorem enabled {c : Source} (path : Chain (Edge c) (t,w) (n+1) target) :
    Scheduling.phase t = .live ∧ ¬ Deadlocked c.cfg w.protocols t := by
  cases path with
  | next edge _ =>
    obtain ⟨_,live,i,took⟩ := edge
    exact ⟨live,fun stuck => (step_iff.mp took).2 (stuck i)⟩

private theorem finish {c : Source} (conn : Connection c) (recurs : Recurrent choice)
    (path : Chain (Edge c) (t,w) n (.returned stop hs bs,z)) (seen : Reached c (t,w)) (offset : Nat) :
    ∃ k, Schedule.run c.graph c.cfg c.policy t w ((List.range' offset k).map choice) = .ok (.returned stop hs bs,z) := by
  induction n generalizing t w offset with
  | zero => cases path.zero; exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨live,active⟩ := enabled path
    obtain ⟨_,_,_,_,held⟩ := conn.grants seen
    obtain ⟨k,same,next⟩ := recurs.serves (policy := c.policy) held active offset
    obtain ⟨u,v,move⟩ := conn.step seen (choice (offset+k))
    have take : Edge c (t,w) (u,v) := ⟨seen,live,_,step_iff.mpr ⟨move,by simp [next]⟩⟩
    obtain ⟨remaining,size,more⟩ := path.remove conn.diamond terminal take
    cases Nat.succ.inj size
    obtain ⟨j,done⟩ := ih more (seen.next move) (offset+k+1)
    refine ⟨k+(j+1),?_⟩
    have range := (List.range'_append (s := offset) (m := k) (n := j+1) (step := 1)).symm
    simp only [Nat.one_mul,List.range'_succ] at range
    rw [range,List.map_append,List.map_cons,Schedule.run_append,same]
    simp only [bind,Except.bind,Schedule.run,move]
    exact done

theorem Connection.fair (conn : Connection c) (first : c.run xs = .ok (.returned stop hs bs,w)) (recurs : Recurrent choice) :
    ∃ n, c.run ((List.range n).map choice) = .ok (.returned stop hs bs,w) := by
  have enough := finish conn recurs (conn.path first) ⟨[],rfl⟩ 0
  simpa only [List.range_eq_range',Source.run] using enough

theorem Connection.completed (conn : Connection c) (first : c.run xs = .ok (.returned stop hs bs,w)) :
    c.run ys = .ok (.returned stop hs bs,w) ↔ count c ys = count c xs := by
  constructor
  · intro ran; exact (conn.unique ran first).1
  · intro len
    obtain ⟨_,_,ran⟩ := conn.progress.stock ys
    obtain ⟨n,size,more⟩ := (conn.path first).remaining conn.diamond terminal (conn.path ran)
    have zero : n = 0 := by omega
    cases zero
    rw [more.zero] at ran
    exact ran

end ViveProofs.Concurrency.Communication
