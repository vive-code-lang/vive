-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Residency.Machine

namespace ViveProofs.Concurrency.Interference.Residency
open Vive.Core Reference

open Scheduler (Task Activation World)
open Interleaving (hit)
open Confluence (thread accepts)
variable {a : Activation}

private def pack (x : Task × World) := (x.1,world x.2)

private theorem basic.direct (ok : basic d ins) : direct ins := by
  unfold Interference.direct; split <;> first | contradiction | rfl

private theorem frame (pc : a.frame.proc.code[a.frame.pc]? = some ins) (ok : bounded ins)
    (ordinary : basic a.frame.proc.decl ins)
    (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Scheduler.active p cfg policy a (world w) = .ok (t,world v) := by
  rw [(normal pc ordinary).1] at ran ⊢
  have no : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = none := by
    rw [hit pc]
    exact (normal (p := p) (cfg := cfg) (policy := policy) (w := w) pc ordinary).2
  obtain ⟨u,move,_⟩ := Confluence.framed no ran
  have again := machine pc ok (basic.direct ordinary) move
  have lift_ : Scheduler.advanceFrame p cfg policy a (world w) = (Scheduler.advanceFrame p cfg policy a w).map pack := by
    simp only [Scheduler.advanceFrame,world,no,move,again,pure_bind]
    cases u with
    | stop => rfl
    | next =>
      simp only [next,Confluence.replace,Confluence.memory,pure,Except.pure,bind,Except.bind]
      generalize a.frame.proc.code[a.frame.pc]! = ins_
      cases ins_ <;> try rfl
      case ret =>
        cases a.saved with
        | nil => rfl
        | cons prior stack => cases h : Scheduler.rejoin prior.cut a.held prior.held <;> simp [h] <;> rfl
      case step op y n =>
        cases op <;> try rfl
        all_goals simp only [Scheduler.allocation?,pure,Except.pure]
        all_goals repeat' first | rfl | contradiction | split
  rw [lift_,ran]
  rfl

private theorem fork (pc : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n)) :
    Scheduler.active p cfg policy a (world w) = (Scheduler.active p cfg policy a w).map pack := by
  simp only [Scheduler.active,hit pc,pure,Except.pure,bind,Except.bind]
  repeat' first | rfl | split

theorem active (ok : accepts (thread a) (fun _ => bounded)) (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Scheduler.active p cfg policy a (world w) = .ok (t,world v) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,thread,pc,Option.any] at ok
  · contradiction
  rename_i ins
  have normalized := bounded.supported (d := a.frame.proc.decl) ok
  unfold allowed at normalized
  split at normalized
  · rw [fork pc,ran]; rfl
  · simp only [Scheduler.active,hit pc] at ran ⊢
    cases ran; rfl
  · exact frame pc ok normalized ran

end ViveProofs.Concurrency.Interference.Residency
