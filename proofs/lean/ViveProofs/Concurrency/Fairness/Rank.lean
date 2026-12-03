-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Fairness.Stock

/-! # A completion bound in stock ticks

    If a subtree reaches its postcondition after k of its own
    selections, under the possible intervening worlds, the stock
    clock reaches that postcondition within k · 2^d ticks. This
    result does not require its siblings to finish. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

open Runnable (boot)
open External (Needs)
open Vive.Runtime.Service (RunOptions)

/-- The bound counts selections of this subtree. The shared world can
    change between visits by the surrounding workers. -/
def Steps (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (post : Task → Prop) : Nat → Task → Prop
  | 0,t => post t
  | k+1,t => phase t = .live ∧ ∀ {i w next z}, Scheduler.step p cfg policy i w t = .ok (next,z) → Steps p cfg policy post k next

def Reaches (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (path : List Bool) (t : Task) (w : World)
    (start limit : Nat) (post : Task → Prop) :=
  ∃ elapsed ≤ limit, ∃ last z child, Schedule.run p cfg policy t w (List.range' start elapsed) = .ok (last,z) ∧
    subtree path last = some child ∧ post child

private theorem followed (head : Schedule.run p cfg policy t w xs = .ok (u,v))
    (tail : Schedule.run p cfg policy u v ys = .ok (last,z)) : Schedule.run p cfg policy t w (xs++ys) = .ok (last,z) := by
  rw [Schedule.run_append,head]
  exact tail

theorem deadline {c : External.Plan p name src} (need : Needs c.method p c.root args mem (fun _ => 0))
    (closed : External.closed p c.names)
    (run : Schedule.run p cfg policy (boot c.root args mem).1 (boot c.root args mem).2 ticks = .ok (t,w))
    (here : subtree path t = some child) (steps : Steps p cfg policy post turns child) (start : Nat) :
    Reaches p cfg policy path t w start (turns * period path) post := by
  induction turns generalizing ticks child start t w with
  | zero => exact ⟨0,Nat.zero_le _,_,_,_,rfl,here,steps⟩
  | succ k ih =>
    obtain ⟨wait,lt,u,v,next,z,pre,loc,_,tick,one⟩ := stock need closed run here steps.1 start
    let elapsed := wait+1
    have part : Schedule.run p cfg policy t w (List.range' start elapsed) = .ok (place next path u,z) := by
      rw [List.range'_concat,Nat.one_mul]
      apply followed pre
      rw [Schedule.run,tick]
      rfl
    obtain ⟨r,limit,_,store,_,tail,at_,ends⟩ := ih (followed run part) (at_place loc) (steps.2 one) (start+elapsed)
    refine ⟨elapsed+r,?_,_,store,_,?_,at_,ends⟩
    · rw [Nat.succ_mul]
      omega
    · rw [←List.range'_append_1]
      exact followed part tail

end ViveProofs.Concurrency.Fairness
