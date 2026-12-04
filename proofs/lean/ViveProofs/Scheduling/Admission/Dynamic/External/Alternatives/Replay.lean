-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Tape

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}
variable {F : Family α} [Inhabited α] {g : Poller σ}


variable (h : Selects F g)
include h

private theorem retrieve (q : ViveProofs.Concurrency.External.Request) (go : q.reply (driver g) s = .ok (v,y)) (tail : List α) :
    ∃ a, q.reply (driver (tape F)) (a::tail) = .ok (v,tail) := by
  unfold ViveProofs.Concurrency.External.Request.reply driver at *
  cases key : q.declaration.nativeLeaf <;> simp only [key] at *
  · contradiction
  obtain ⟨a,got⟩ := h go
  exact ⟨a,reading.mpr ⟨got,rfl⟩⟩

/-- Replay one actual call by selecting its observed reply.
    A local scheduler step consumes no provider response. -/
theorem replay_step (go : Hosted.step (driver g) p cfg pol i (w,s) t vote = .ok (u,x,k)) (tail : List α) :
    ∃ xs, Hosted.step (driver (tape F)) p cfg pol i (w,xs) t vote = .ok (u,x,tail) := by
  obtain ⟨⟨_,_,_⟩,look⟩ := ViveProofs.Concurrency.External.probe go
  cases ViveProofs.Concurrency.External.interaction look with
  | local_ result_ =>
    rw [result_ (driver g) s] at go
    refine ⟨tail,?_⟩
    rw [result_]
    cases go
    rfl
  | @call _ r cont _ step =>
    rw [step] at go
    cases reply : r.reply (driver g) s <;> rw [reply] at go
    · contradiction
    rename_i pair
    obtain ⟨v,y⟩ := pair
    obtain ⟨a,hit⟩ := retrieve (g := g) (F := F) h r reply tail
    refine ⟨a::tail,?_⟩
    rw [step,hit]
    cases go
    rfl

/-- Every finite successful schedule of a stateful provider
    can be replayed exactly with a finite tape of admissible
    responses and an arbitrary unused suffix. -/
theorem replay (run : Hosted.run (driver g) p cfg pol t (w,s) ts vote = .ok (u,x,k)) (tail : List α) :
    ∃ xs, Hosted.run (driver (tape F)) p cfg pol t (w,xs) ts vote = .ok (u,x,tail) := by
  induction ts generalizing t w s with
  | nil => cases run; exact ⟨tail,rfl⟩
  | cons i ts ih =>
    obtain ⟨⟨t',w',s'⟩,one,more⟩ := Result.bind_ok run
    obtain ⟨ys,rest⟩ := ih more
    obtain ⟨xs,first_⟩ := replay_step (g := g) (F := F) h one ys
    exact ⟨xs,by rw [Hosted.run,first_]; exact rest⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
