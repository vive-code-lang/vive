-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Session
import ViveProofs.Concurrency.Serial.Left

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (Chain)

theorem idle : Script d p cfg policy (.returned stop hs bs) s bits ticks (.returned stop hs bs) s bits := by
  induction ticks with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

namespace Session
variable {e : Session σ} (ok : e.Model)
include ok

/-- A scripted execution projects to any relation covering
    the selected transitions at reachable states. Only live
    turns count towards the path length. -/
theorem Model.walk {P : Nat → Prop} {R : Data → Data → Prop}
    (transfer : ∀ {i t s b v}, P i → e.Seen t s → e.advance i (data t s b) v → R (data t s b) v)
    (path_ : e.follows t s bits ticks u z rest) (allowed : ∀ i ∈ ticks, P i) (located : e.Seen t s) :
    ∃ n ≤ ticks.length, (phase u = .live → n = ticks.length) ∧
      Chain R (data t s bits) n (data u z rest) ∧ z.2 = s.2 := by
  induction path_ with
  | nil => exact ⟨0,by simp,fun _ => rfl,.stop,rfl⟩
  | @cons tick first t b mid v ts last state rest step tail ih =>
    by_cases live : phase t = .live
    · obtain ⟨move,kept⟩ := ok.advance located live step
      obtain ⟨n,le,size,more,host⟩ := ih (fun i h => allowed i (List.mem_cons_of_mem _ h)) (located.after step)
      exact ⟨n+1,Nat.succ_le_succ le,fun h => congrArg Nat.succ (size h),
        .next (transfer (allowed tick List.mem_cons_self) located move) more,host.trans kept⟩
    · cases t <;> try contradiction
      cases Script.unique (Script.cons step tail) idle
      exact ⟨0,Nat.zero_le _,fun h => (live h).elim,.stop,rfl⟩

theorem Model.left (path_ : e.path bits (List.replicate n 0) t s r) :
    ∃ k ≤ n, ordered e.graph e.cfg e.policy (e.origin bits) k (data t s r) ∧ s.2 = e.host := by
  obtain ⟨k,le,_,ch,kept⟩ := ok.walk (P := (· = 0)) (R := e.advance 0) (fun h _ step => by cases h; exact step)
    path_ (fun i h => (List.mem_replicate.mp h).2) e.initial_seen
  exact ⟨k,by simpa using le,ch,kept⟩

private theorem Model.realize (start_ : e.Seen t s) (path_ : Chain (e.advance 0) (data t s bits) n x) :
    ∃ u z rest, e.follows t s bits (List.replicate n 0) u z rest ∧ data u z rest = x ∧ z.2 = s.2 := by
  induction n generalizing t s bits with
  | zero => cases path_; exact ⟨_,_,_,.nil,rfl,rfl⟩
  | succ n ih =>
    cases path_ with
    | next first tail =>
      obtain ⟨u,v,act,rfl,kept⟩ := ok.actual start_ first
      obtain ⟨_,_,_,more,finish,preserved⟩ := ih (start_.after act) tail
      exact ⟨_,_,_,.cons act more,finish,preserved.trans kept⟩

theorem Model.complete (steps : ordered e.graph e.cfg e.policy (e.origin bits) n (Serial.final answer (m,r))) :
    ∃ hs bs w, e.path bits (List.replicate n 0) (.returned answer hs bs) (w,e.host) r ∧ w.memory = m := by
  obtain ⟨t,⟨w,host⟩,_,run,eq,kept⟩ := ok.realize e.initial_seen steps
  change host = e.host at kept
  subst host
  obtain ⟨task,mem⟩ := Prod.mk.inj eq
  obtain ⟨memo,rfl⟩ := Prod.mk.inj mem
  obtain ⟨hs,bs,rfl⟩ := Confluence.job.done task
  exact ⟨hs,bs,w,run,memo⟩

end Session

end ViveProofs.Scheduling.Admission.Dynamic
