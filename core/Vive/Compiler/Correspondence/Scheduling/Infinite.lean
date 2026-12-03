-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Infinite
import Vive.Compiler.Correspondence.Scheduling.Recording

/-! Divergence of a scheduled computation requires a live tree at
    every step of one infinite execution. A provider can return a wait
    indefinitely. Unmatched jumps consume a finite amount of work on
    the current tree, so they cannot account for an infinite run alone. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Task)

def Continues (f : Runner σ) (s t : Task × σ) :=
  phase s.1 = .live ∧ ∃ tick, Scheduler.visit (f tick) tick s.2 s.1 = .ok t

/-- Some sequence of worker selections runs forever (may-divergence).
    The idle visits after a root returns are excluded. -/
abbrev Diverges (f : Runner σ) (s : Task × σ) := Analysis.Infinite (Continues f) s

private def Following (p : Checked) (scope : Scope) (rel : σ → τ → Prop)
    (f : Runner σ) (target : Task × τ) :=
  ∃ source, Diverges f source ∧ Together p scope rel source target

variable {σ τ : Type} {rel : σ → τ → Prop} {f : Runner σ} {g : Runner τ}

/-- One real target visit can be reached after finitely many source
    jumps. A target jump can also keep the entire source witness. -/
private theorem more (d : Diverges f (a,s)) (pair : Tasks p scope a b) (states : rel s t)
    (steps : ∀ tick, Handlers p scope rel (f tick) (g tick)) :
    ∃ target, Continues g (b,t) target ∧ Following p scope rel f target := by
  obtain ⟨⟨x,u⟩,⟨live,tick,ran⟩,tail⟩ := d.tail
  have right : phase b = .live := pair.phase_eq.symm.trans live
  change Scheduler.visit (f tick) tick s a = .ok (x,u) at ran
  cases pair.coupled (tick := tick) (steps tick) states with
  | common _ same =>
    rw [ran] at same
    cases next : Scheduler.visit (g tick) tick t b with
    | error e => rw [next] at same; contradiction
    | ok target =>
      rw [next] at same
      exact ⟨target,⟨right,tick,next⟩,_,tail,same⟩
  | source jump linked =>
    cases Except.ok.inj (jump.ran.symm.trans ran)
    exact more tail linked states steps
  | target jump linked =>
    exact ⟨_,⟨right,tick,jump.ran⟩,_,d,linked,states⟩
termination_by remaining a
decreasing_by exact jump.decreases

theorem Tasks.infinite (pair : Tasks p scope a b) (d : Diverges f (a,s)) (states : rel s t)
    (steps : ∀ tick, Handlers p scope rel (f tick) (g tick)) : Diverges g (b,t) := by
  have begin : Following p scope rel f (b,t) := ⟨_,d,pair,states⟩
  apply Analysis.Infinite.coinduct begin
  rintro ⟨b,t⟩ ⟨⟨a,s⟩,d,pair,hosts⟩
  exact more d pair hosts steps

end Vive.Compiler.Correspondence.Scheduling
