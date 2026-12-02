-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Progress

/-! The actual scheduler underneath a waiting caller. The children of a
    join keep their own stacks. Only the caller of the join is extended. -/
namespace Vive.Core.Reference.Interleaving
open Scheduler (Activation Task)

structure Context where
  caller : Machine.Continuation
  banks : Array System.Row
  tail : Bool

def Context.extend (k : Context) (a : Activation) : Activation :=
  {a with stack := a.stack ++ [k.caller], saved := a.saved ++ [⟨plainCut,noGrants,k.banks,k.caller.args,k.tail⟩]}

def Context.resume (k : Context) (tag : Bool) (s : Slots) : Machine.Frame :=
  {k.caller.caller with
    pc := if tag then k.caller.yes else k.caller.no
    slots := restoreArgs k.caller.caller.slots k.caller.args (restoreParents k.caller.parents s)}

def Context.enclose (k : Context) (banks : Array System.Row) : Task → Task
  | .active a => .active (k.extend a)
  | .joining a site cut l r => .joining (k.extend a) site cut l r
  | .returned (.returned tag slots) .. => .active {frame := k.resume tag slots, held := noGrants,banks}
  | t => t

def ongoing (t : Task) := !(t matches .returned ..)

private theorem Context.primitive (k : Context) {a : Activation} (rule : Rule entry row op edges)
    (atPC : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (opstep : runOp policy a.frame.slots w.memory op = .ok out)
    (step : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Scheduler.active p cfg policy (k.extend a) w = .ok (k.enclose merged t,v) := by
  have selected := hit atPC
  cases rule <;> simp [Scheduler.active,Scheduler.advanceFrame,Context.extend,selected,Machine.advance,atPC,
    opstep,bind,Except.bind,pure,Except.pure] at step ⊢
  case release => split at step <;> rename_i edit <;> simp [edit,Context.enclose,Context.extend] at step ⊢ <;> obtain ⟨rfl,rfl⟩ := step <;> exact ⟨rfl,rfl⟩
  all_goals obtain ⟨rfl,rfl⟩ := step; exact ⟨rfl,rfl⟩

private theorem Cursor.enclose {c : Worker p q} (k : Context) (here : Cursor c policy args base f input i a)
    (fit : Backed args w.memory) (step : Scheduler.active p cfg policy a w = .ok (t,v)) :
    ∃ merged, Scheduler.active p cfg policy (k.extend a) w = .ok (k.enclose merged t,v) := by
  cases here with
  | @here scope pc row current start stack saved slots banks seen frames live path =>
    obtain ⟨_,⟨_,_,_,same,_,atPC,action⟩,_⟩ := c.closed _ seen
    cases Except.ok.inj (same.symm.trans frames.found)
    dsimp only at atPC
    cases action with
    | step rule =>
      obtain ⟨_,_,op,_⟩ := rule.sound (policy := policy) live fit
      exact ⟨#[],k.primitive rule atPC op step⟩
    | jump =>
      simp [Scheduler.active,Scheduler.advanceFrame,Context.extend,hit atPC,Machine.advance,atPC,
        bind,Except.bind,pure,Except.pure] at step ⊢
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨⟨#[],rfl⟩,rfl⟩
    | call callee cut _ =>
      simp [Scheduler.active,Scheduler.advanceFrame,Context.extend,hit atPC,Machine.advance,atPC,
        prepare_empty,callee.found,callee.plain,Machine.frame,cut,split,bind,Except.bind,pure,Except.pure] at step ⊢
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨⟨#[],rfl⟩,rfl⟩
    | finish _ =>
      cases frames with
      | root =>
        cases k with | mk caller keep trailing =>
          cases trailing <;> simp [Scheduler.active,Scheduler.advanceFrame,Context.extend,hit atPC,Machine.advance,
            atPC,rejoin,bind,Except.bind,pure,Except.pure] at step ⊢
          all_goals obtain ⟨rfl,rfl⟩ := step; exact ⟨⟨_,rfl⟩,rfl⟩
      | call =>
        simp [Scheduler.active,Scheduler.advanceFrame,Context.extend,hit atPC,Machine.advance,
          atPC,rejoin,bind,Except.bind,pure,Except.pure] at step ⊢
        obtain ⟨rfl,rfl⟩ := step
        exact ⟨⟨#[],rfl⟩,rfl⟩
    | fork gate =>
      have seen := gate.found
      change Parallel.site current pc = .ok gate.site at seen
      simp only [Scheduler.active,Context.extend,hit atPC,seen,gate.left.found,gate.right.found,
        Machine.frame,gate.cut,split,bind,Except.bind,pure,Except.pure] at step ⊢
      split at step <;> rename_i ok <;> simp [ok] at step ⊢
      all_goals obtain ⟨rfl,rfl⟩ := step; exact ⟨⟨#[],rfl⟩,rfl⟩

private theorem Context.join (k : Context) (left : Ordinary l) (right : Ordinary r)
    (step : Scheduler.step p cfg policy tick w (.joining a site plainCut l r) = .ok (t,v)) :
    Scheduler.step p cfg policy tick w (.joining (k.extend a) site plainCut l r) = .ok (k.enclose bs t,v) := by
  cases left <;> cases right
  case done.done =>
    rw [Scheduler.step,Scheduler.visit] at step ⊢
    simp [rejoin,bind,Except.bind,pure,Except.pure] at step ⊢
    obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,rfl⟩
  all_goals
    rw [Scheduler.step,Scheduler.visit] at step ⊢ <;> try {intros; contradiction}
    split at step <;> rename_i choose <;> simp only [choose, ↓reduceIte] <;>
      try contradiction
    all_goals obtain ⟨⟨_,_⟩,go,done⟩ := Result.bind_ok step; cases done; simp [go,bind,Except.bind,pure,Except.pure,Context.enclose]

/-- A root step and the same step under an extra call continuation
    have the same memory effect. An exit restores the waiting caller. -/
theorem Tree.enclose {c : Worker p q} (k : Context) (held : Tree c policy args base f input t)
    (fit : Backed args w.memory) (still : ongoing t)
    (step : Scheduler.step p cfg policy tick w t = .ok (u,v)) :
    ∃ merged, Scheduler.step p cfg policy tick w (k.enclose bs t) = .ok (k.enclose merged u,v) := by
  cases held with
  | done => contradiction
  | running here => exact here.enclose k fit step
  | nested _ _ _ _ l r => exact ⟨#[], k.join l.ordinary r.ordinary step⟩

end Vive.Core.Reference.Interleaving
