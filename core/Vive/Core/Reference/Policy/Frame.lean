-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Policy.Primitive
import Vive.Core.Reference.Interleaving.Launch
import Vive.Core.Reference.InstructionStep

/-! One policy question fixes a complete step of either reference
    machine, including bank bookkeeping at calls and allocations. -/
namespace Vive.Core.Reference.Policy
open Vive.Core Reference

def question (f : Machine.Frame) (m : Memory) : Question :=
  match f.proc.code[f.pc]! with
  | .step op .. => need f.slots m op
  | _ => .fixed

theorem advance {f : Machine.Frame} (ans : (question f m).answer p = (question f m).answer q) :
    Machine.advance g p f stack m = Machine.advance g q f stack m := by
  cases pc : f.proc.code[f.pc]? with
  | none => simp only [Machine.advance,pc]
  | some ins =>
    cases ins with
    | ret | fault | jump => simp only [Machine.advance,pc]
    | step op _ _ =>
      rcases Machine.call_or_primitive op with ⟨_,_,_,_,rfl⟩ | plain
      · simp only [Machine.advance,pc]
      · simp only [question,Interleaving.hit pc] at ans
        rw [Machine.advance_primitive pc plain,Machine.advance_primitive pc plain,primitive ans]

theorem frame {a : Scheduler.Activation} {w : Scheduler.World} (ans : (question a.frame w.memory).answer p = (question a.frame w.memory).answer q) :
    Scheduler.advanceFrame g cfg p a w = Scheduler.advanceFrame g cfg q a w := by
  dsimp only [Scheduler.advanceFrame]
  rw [advance ans]

theorem active {a : Scheduler.Activation} {w : Scheduler.World} (ans : (question a.frame w.memory).answer p = (question a.frame w.memory).answer q) :
    Scheduler.active g cfg p a w = Scheduler.active g cfg q a w := by
  have frames := frame (g := g) (cfg := cfg) ans
  generalize site : a.frame.proc.code[a.frame.pc]! = ins
  dsimp only [Scheduler.active]
  rw [site]
  cases ins <;> try exact frames
  case step op _ _ =>
    cases op <;> first | exact frames | rfl | skip
    simp only [question,site,need,Question.answer] at ans
    rw [ans]

end Vive.Core.Reference.Policy
