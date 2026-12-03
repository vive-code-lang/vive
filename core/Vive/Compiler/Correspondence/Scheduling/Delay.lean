-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Segment

/-! For a corresponding pair of live leaves, reduce the finite chain of
    unmatched jumps. A pair of jumps can always advance in lockstep,
    including when both controls are in an endless jump cycle. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task)

def relocate (a : Activation) (pc : Nat) := {a with frame := {a.frame with pc}}

def Jumps (advance : Stepper σ) := ∀ a s dst, a.frame.proc.code[a.frame.pc]? = some (.jump dst) →
  advance a s = .ok (.active (relocate a dst),s)

/-- At paired instructions the handlers agree on their effect. At a
    jump each moves only its own PC and leaves its host unchanged. -/
structure Handlers (p : Checked) (scope : Scope) (rel : σ → τ → Prop)
    (first : Stepper σ) (second : Stepper τ) : Prop where
  pair : ∀ a b s t, rel s t → Activations p scope a b → Ready p scope a b →
    Advance p scope rel (first a s) (second b t)
  left : Jumps first
  right : Jumps second

private theorem Activations.relocateLeft (h : Activations p scope a b)
    (next : Site p scope a.frame.proc b.frame.proc dst b.frame.pc) :
    Activations p scope (relocate a dst) b := by
  cases h with | at_ _ saved => exact .at_ next saved

private theorem Activations.relocateRight (h : Activations p scope a b)
    (next : Site p scope a.frame.proc b.frame.proc a.frame.pc dst) :
    Activations p scope a (relocate b dst) := by
  cases h with | at_ _ saved => exact .at_ next saved

private theorem now (h : Handlers p scope rel f g) (hosts : rel s t)
    (pair : Activations p scope a b) (ready : Ready p scope a b) :
    Transfers p scope rel f g tick (.active a) s (.active b) t :=
  Transfers.same (ready.operation_eq pair) (h.pair a b s t hosts pair ready)

private theorem arrive (h : Handlers p scope rel f g) (hosts : rel s t)
    (pair : Activations p scope a b) (count : Nat) (live : jumping a.frame.proc a.frame.pc = false)
    (ends : jumping b.frame.proc (Alignment.skip b.frame.proc count b.frame.pc) = false) :
    Transfers p scope rel f g tick (.active a) s (.active b) t := by
  cases pair.site.motion with
  | same ready => exact now h hosts pair ready
  | left _ hit _ _ _ => simp [jumping,hit] at live
  | @right dst _ hit _ _ next =>
    cases count with
    | zero => simp [Alignment.skip,jumping,hit] at ends
    | succ n =>
      simp only [Alignment.skip,hit] at ends
      obtain ⟨reply,span,target⟩ := arrive (tick := tick) h hosts (pair.relocateRight next) n live ends
      exact ⟨reply,.delay (by simp [action,operation,hit]) (h.right _ _ _ hit) rfl span,target⟩

theorem Handlers.transfer (h : Handlers p scope rel f g) (hosts : rel s t)
    (pair : Activations p scope a b) :
    Transfers p scope rel f g tick (.active a) s (.active b) t := by
  cases pair.site.motion with
  | same ready => exact now h hosts pair ready
  | left _ hit _ _ next =>
    refine ⟨.ok (.active b,t),?_,?_⟩
    · simp only [action,operation,hit]; exact .stay
    · rw [Scheduler.visit,h.left _ _ _ hit]
      exact ⟨.active (pair.relocateLeft next),hosts⟩
  | right _ _ finite live _ => exact arrive h hosts pair b.frame.proc.code.size live finite

end Vive.Compiler.Correspondence.Scheduling
