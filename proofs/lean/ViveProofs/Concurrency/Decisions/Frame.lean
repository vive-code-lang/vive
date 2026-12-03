-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Decisions.Primitive
import Vive.Core.Reference.Interleaving.Closed

/-! One policy question fixes a complete step of either reference
    machine, including bank bookkeeping at calls and allocations. -/
namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference

def question (f : Machine.Frame) (m : Memory) : Question :=
  match f.proc.code[f.pc]! with
  | .step op .. => need f.slots m op
  | _ => .fixed

theorem advance {f : Machine.Frame} (ans : (question f m).answer p = (question f m).answer q) :
    Machine.advance g p f stack m = Machine.advance g q f stack m := by
  cases pc : f.proc.code[f.pc]?
  · simp [Machine.advance,pc]
  rename_i instr
  simp only [question,Interleaving.hit pc] at ans
  cases instr <;> simp [Machine.advance,pc]
  rename_i op y n
  have same := primitive ans
  split <;> try rfl
  rename_i eq
  cases eq
  rw [same]

theorem frame {a : Scheduler.Activation} {w : Scheduler.World} (ans : (question a.frame w.memory).answer p = (question a.frame w.memory).answer q) :
    Scheduler.advanceFrame g cfg p a w = Scheduler.advanceFrame g cfg q a w := by
  unfold Scheduler.advanceFrame
  simp only [advance ans]

theorem active {a : Scheduler.Activation} {w : Scheduler.World} (ans : (question a.frame w.memory).answer p = (question a.frame w.memory).answer q) :
    Scheduler.active g cfg p a w = Scheduler.active g cfg q a w := by
  have frames := frame (g := g) (cfg := cfg) ans
  unfold Scheduler.active
  dsimp only
  split <;> try rfl
  · rename_i y n site
    simp only [question,site,need,Question.answer] at ans
    rw [ans]
  · exact frames

end ViveProofs.Concurrency.Decisions
