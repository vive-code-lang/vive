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

/-- Count the initial jumps among the next n instructions. A current
    unilateral jump is certified to reach an action within the code. -/
def hops (q : CheckedProc) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => match q.code[i]? with
    | some (.jump dst) => hops q n dst + 1
    | _ => 0

private theorem hops_next {q : CheckedProc} (hit : q.code[i]? = some (.jump dst)) :
    hops q (n+1) i = hops q n dst + 1 := by rw [hops,hit]

private theorem hops_same (h : jumping q (Alignment.skip q n i) = false) :
    hops q (n+1) i = hops q n i := by
  induction n generalizing i with
  | zero =>
    simp only [Alignment.skip] at h
    unfold hops
    split <;> simp_all [jumping]
  | succ n ih =>
    rw [Alignment.skip] at h
    split at h
    · rename_i dst hit
      rw [hops_next hit,hops_next hit,ih h]
    · simp only [hops]

/-- Only active leaves can take a jump. A parked caller regains
    control on the next join, which is an observable step. -/
def remaining : Task → Nat
  | .active a => hops a.frame.proc a.frame.proc.code.size a.frame.pc
  | .joining _ _ _ l r => remaining l + remaining r
  | .returned .. => 0

private theorem shorter {a : Activation} (hit : a.frame.proc.code[a.frame.pc]? = some (.jump dst))
    (bounded : jumping a.frame.proc (Alignment.head a.frame.proc a.frame.pc) = false) :
    remaining (.active (relocate a dst)) < remaining (.active a) := by
  have h := hops_same bounded
  rw [hops_next hit] at h
  simp only [remaining,relocate]
  omega

structure Unmatched (move : Stepper σ) (tick : Nat) (before after : Task) (s : σ) : Prop where
  silent : action tick before = none
  ran : Scheduler.visit move tick s before = .ok (after,s)
  unchanged : snapshot before = snapshot after
  decreases : remaining after < remaining before

private theorem Unmatched.nest {b : Branch} (h : Unmatched f (tick/2) x y s) (pick : b.selected tick x) :
    Unmatched f tick (b.place x) (b.place y) s := by
  refine ⟨by rw [b.action pick,h.silent]; rfl,by rw [b.visit pick,h.ran]; rfl,Branch.same h.unchanged b,?_⟩
  have less := h.decreases
  unfold Branch.place
  cases b.side <;> simp only [remaining] <;> omega

/-- Either both schedulers visit corresponding instructions, or one
    of them moves through an unpaired, finite chain of jumps. -/
inductive Coupled (p : Checked) (scope : Scope) (rel : σ → τ → Prop) (f : Stepper σ) (g : Stepper τ)
    (tick : Nat) (left : Task) (s : σ) (right : Task) (t : τ) : Prop where
  | common (label : action tick left = action tick right)
      (step : Advance p scope rel (Scheduler.visit f tick s left) (Scheduler.visit g tick t right))
  | source (move : Unmatched f tick left next s) (link : Tasks p scope next right)
  | target (move : Unmatched g tick right next t) (link : Tasks p scope left next)

theorem Handlers.coupled (h : Handlers p scope rel f g) (hosts : rel s t)
    (pair : Activations p scope a b) :
    Coupled p scope rel f g tick (.active a) s (.active b) t := by
  cases pair.site.motion with
  | same ready => exact .common (Ready.operation_eq ready pair) (h.pair a b s t hosts pair ready)
  | left _ hit finite _ next =>
    exact .source ⟨by simp [action,operation,hit],h.left _ _ _ hit,rfl,shorter hit finite⟩
      (.active (pair.relocateLeft next))
  | right _ hit finite _ next =>
    exact .target ⟨by simp [action,operation,hit],h.right _ _ _ hit,rfl,shorter hit finite⟩
      (.active (pair.relocateRight next))

theorem Coupled.nest (a b : Branch) (eq : a.side = b.side)
    (sel : a.selected tick x) (pick : b.selected tick y)
    (pair : ∀ x y, Tasks p scope x y → Tasks p scope (a.place x) (b.place y))
    (move : Coupled p scope rel f g (tick/2) x s y t) :
    Coupled p scope rel f g tick (a.place x) s (b.place y) t := by
  cases move with
  | common label step =>
    refine .common (by rw [a.action sel,b.action pick,eq,label]) ?_
    rw [a.visit sel,b.visit pick]
    apply Results.map step
    intro l r h
    exact ⟨pair _ _ h.1,h.2⟩
  | source step h => exact .source (step.nest sel) (pair _ _ h)
  | target step h => exact .target (step.nest pick) (pair _ _ h)

end Vive.Compiler.Correspondence.Scheduling
