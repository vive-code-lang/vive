-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Layout

/-! Confirm each path of a lap against the same invariant. A continuing
    lap takes the backedge with its incremented counter and next memory.
    Each interrupting lap returns the specified public words and memory. -/
namespace Vive.Core.Reference.Library.Bytes.Walk
open Adapter Symbolic

def PathEffect (p : Checked) (q : CheckedProc) (l : Layout) (branch : Path) (_units fuel : Nat) :=
  ∀ d : Point (some branch),
    let f := l.entry q d.req d.i d.saved
    if branch.continues then ∃ saved, Leads p d.req.policy fuel f d.mem (l.entry q d.req (d.i+1) saved) d.after
    else Returns p d.req.policy fuel f d.mem (d.req.answer branch).isSome (d.req.slots (d.req.answer branch))
      (if branch.writes then d.after else d.mem)

private theorem fuel (budget : cost.bound n ≤ k) : (cost : Cost).fixed ≤ k := by
  unfold Cost.bound at budget
  omega

private theorem status (r : Request) (s : Path) : (s != .trap) = (r.answer s).isSome := by cases s <;> rfl

private theorem memory (d : Point (some s)) :
    (env d).memory (if s.writes then 1 else 0) = if s.writes then d.after else d.mem := by
  split <;> rfl

private def lap? (p : Checked) (q : CheckedProc) (l : Layout) (s : Path) : Option (Plan (PathEffect p q l s)) := do
  let read := reader p (some s)
  let from_ := l.state (.ref .offset)
  if go : s.continues then
    let step ← read.segment? q l.pc l.pc from_ (again := true)
    let target ← step.land? (l.state (.ref .next)) 1
    return ⟨target.cost,fun _ k budget d => by
      dsimp only
      rw [if_pos go]
      obtain ⟨saved,proof⟩ := target.reaches d
      simp only [site,readerEnv,from_,Layout.current,Layout.atIndex] at proof
      change Leads p d.req.policy target.cost.fixed _ _ _ _ at proof
      exact ⟨saved,fun rest => (proof rest).extend (Nat.add_le_add_right (fuel budget) _)⟩⟩
  else
    let stop ← read.from? q l.pc from_ 0
    let target ← stop.finish? (s != .trap) (output s) (if s.writes then 1 else 0)
    return ⟨target.cost,fun _ k budget d => by
      dsimp only
      rw [if_neg go]
      have eval := target.runs d
      simp only [site,readerEnv,from_,Layout.current,finish,memory] at eval
      rw [←status d.req]
      exact eval.extend (fuel budget)⟩

structure Paths (p : Checked) (q : CheckedProc) (l : Layout) where
  start : Landing (readerEnv none) p q (entry env q input) 0 l.pc (l.state (.lit 0)) 0
  lap : Plan (fun n k => ∀ s, PathEffect p q l s n k)

def paths? (p : Checked) (q : CheckedProc) (l : Layout) : Option (Paths p q l) := do
  let start ← (reader p none).prelude? q l.pc input
  let init ← start.land? (l.state (.lit 0))
  let laps ← Plan.partition Path.all Path.covers (lap? p q l)
  return ⟨init,laps⟩

end Vive.Core.Reference.Library.Bytes.Walk
