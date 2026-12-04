-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Deferred

namespace ViveProofs.Scheduling.Admission.Dynamic.External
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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}

private theorem fixed_branch {q : Branch} (route : q.selected i t) (r : Scheduler.visit f (i/2) s t = .ok (t,s)) :
    Scheduler.visit f i s (q.place t) = .ok (q.place t,s) := by rw [q.visit route,r]; rfl

private theorem fixed_turn (sel : pick i t = some a) (same : f a s = .ok (.active a,s)) :
    Scheduler.visit f i s t = .ok (t,s) := by
  induction t generalizing i with
  | active => cases Option.some.inj sel; exact same
  | returned => cases sel
  | joining q site cut l r il ir =>
    cases edge : turn i l r <;> simp only [pick,edge] at sel <;> try contradiction
    rename_i side
    cases side
    · exact fixed_branch (q := ⟨q,site,cut,.left,r⟩) edge (il sel)
    · exact fixed_branch (q := ⟨q,site,cut,.right,l⟩) edge (ir sel)

theorem delayed_turn (ok : take (deferred d) p cfg policy i s t bits = .ok (u,z)) :
    take d p cfg policy i s t bits = .ok (u,z) ∨ t = u ∧ s = z ∧ asked i t = false := by
  by_cases bad : ∃ a, pick i t = some a ∧ ∃ (req : Request p a.frame) (label : String), d req.callee.decl req.values s.1.memory s.2 = .error label
  · obtain ⟨a,sel,req,err,h⟩ := bad
    obtain ⟨w,host⟩ := s
    have keep : take (deferred d) p cfg policy i (w,host) t bits = .ok (t,w,host) := by
      apply fixed_turn sel
      rw [Hosted.Invocation.selected req.site req.prepared req.found req.native]
      rw [deferred,h]
      rfl
    have eq := Prod.mk.inj (Except.ok.inj (keep.symm.trans ok))
    exact .inr ⟨eq.1,eq.2,by simp [asked,sel,ordinary req.site]⟩
  · left
    rw [←same_turn (d := d)] at ok
    · exact ok
    intro a sel req
    cases failed : d req.callee.decl req.values s.1.memory s.2
    · exact (bad ⟨a,sel,req,_,failed⟩).elim
    · rfl

theorem delay_path (run : Script d p cfg policy t s b xs u z r) : Script (deferred d) p cfg policy t s b xs u z r := by
  induction run with
  | nil => exact .nil
  | cons one _ ih => exact .cons (defer_step one) ih

/-- A path that used a postponed diagnostic can be shortened
    while retaining its endpoint and remaining proposals. -/
theorem shorten (run : Script (deferred d) p cfg policy t s b xs u z r) :
    Script d p cfg policy t s b xs u z r ∨
      ∃ ys : List Nat, ys.length < xs.length ∧ Script (deferred d) p cfg policy t s b ys u z r := by
  induction run with
  | nil => exact .inl .nil
  | @cons i _ _ _ _ _ ys _ _ _ one rest ih =>
    rcases delayed_turn one with real|⟨rfl,rfl,off⟩
    · rcases ih with tail|⟨ts,lt,r⟩
      · exact .inl (.cons real tail)
      · exact .inr ⟨i::ts,Nat.succ_lt_succ lt,.cons one r⟩
    · simp only [off,Bits.next,Bool.false_eq_true,↓reduceIte] at rest
      exact .inr ⟨ys,by simp,rest⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
