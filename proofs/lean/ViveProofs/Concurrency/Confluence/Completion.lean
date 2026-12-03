-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Leaves
import Vive.Core.Reference.Interleaving.Runnable.Prefix

/-! A single completed schedule certifies confluence on its exercised
    instructions. The second schedule may start with different bank
    identifiers and backing bytes. If it can run, its ordinary output
    and the minimum number of turns are determined by the first run. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference Interleaving
open Scheduler (Task World)
open Vive.Runtime.Service (RunOptions)

def Converges (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Job) (duration : Nat)
    (ok : Bool) (slots : Slots) (history : List Thread) :=
  (∀ f ∈ history, f.eligible) ∧
    ∃ serial, Eval (Local p cfg policy (fun a => a.eligible)) t duration ok slots serial ∧ history.Perm serial

theorem converges (ran : Schedule.run p cfg policy t w ticks = .ok (.returned (.returned ok slots) hs bs,z))
    (eligible : (frames p cfg policy t w ticks).all Thread.eligible) :
    Converges p cfg policy (job t) (elapsed p cfg policy t w ticks) ok slots (frames p cfg policy t w ticks) := by
  have safe := List.all_eq_true.mp eligible
  exact ⟨safe,(project safe ran).1.finished⟩

private theorem exhausted (h : Eval R (.done s) n ok slots xs) : n = 0 := by cases h; rfl

theorem Converges.duration (h : Converges p cfg policy (job t) k ok slots history)
    (ran : Schedule.run p cfg policy t w ticks = .ok (.returned result_ hs bs,z)) : k ≤ ticks.length := by
  obtain ⟨_,_,canon,_⟩ := h
  have path := (project (P := fun _ => True) (fun _ _ => trivial) ran).1
  obtain ⟨_,rest,_⟩ := canon.follow determines path
  have := exhausted rest
  omega

theorem Converges.result (h : Converges p cfg policy (job t) k ok slots history)
    (ran : Schedule.run p cfg policy t w ticks = .ok (u,z)) (budget : k ≤ ticks.length) :
    (∃ hs bs, u = .returned (.returned ok slots) hs bs) ∧
      (frames p cfg policy t w ticks).Perm history ∧
      z.memory = perform (fields (frames p cfg policy t w ticks)) w.memory := by
  obtain ⟨allowed,_,canon,old⟩ := h
  obtain ⟨run,eff⟩ := project (P := fun _ => True) (fun _ _ => trivial) ran
  obtain ⟨done,ord⟩ := canon.completed determines run budget
  have perm := ord.trans old.symm
  exact ⟨job.done done,perm,eff.performs (fun x hx => allowed x (perm.mem_iff.mp hx))⟩

/-- The output and a permutation of issued field stores follow for all
    schedules of sufficient length when the root has progress. -/
theorem Converges.run (h : Converges p cfg policy (job t) k ok slots history)
    (ready : Runnable.Throughout p cfg policy Hosted.closed t w () (fun _ _ => true)) (budget : k ≤ ticks.length) :
    ∃ hs bs z, Schedule.run p cfg policy t w ticks = .ok (.returned (.returned ok slots) hs bs,z) ∧
      (frames p cfg policy t w ticks).Perm history ∧
      z.memory = perform (fields (frames p cfg policy t w ticks)) w.memory := by
  obtain ⟨_,_,ran⟩ := ready.stock ticks
  obtain ⟨⟨_,_,rfl⟩,props⟩ := h.result ran budget
  exact ⟨_,_,_,ran,props⟩

/-- A recorded witness with a concrete horizon and all exercised
    instructions. The horizon suffices for every scheduling strategy. -/
structure Witness (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (initial : Job) where
  horizon : Nat
  ok : Bool
  slots : Slots
  history : List Thread
  completion : Converges p cfg policy initial horizon ok slots history

def witness? (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) (ticks : List Nat) :
    Option (Witness p cfg policy (job t)) :=
  let run := observe p cfg policy t w ticks
  match h : run.result with
  | .ok (.returned (.returned ok slots) ..,_) =>
    if good : run.frames.all Thread.eligible then
      some ⟨run.elapsed,ok,slots,run.frames,converges (recorded.symm.trans h) good⟩
    else none
  | _ => none

end ViveProofs.Concurrency.Confluence
