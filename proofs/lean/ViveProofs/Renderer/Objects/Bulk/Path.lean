-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Ready

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine

private theorem eval_noFault (b : Block) :
    b.eval vars cells heap base ≠ some (.fault s m) := by
  cases b <;> simp [Block.eval,Machine.fragment,Option.bind_eq_some,Option.map_eq_some]

theorem step_noFault : Machine.step c base f ≠ .fault s m := by
  unfold Machine.step
  cases c.fetch f.label with
  | none => simp
  | some b =>
    simp only [Option.bind]
    cases e : b.eval c.worker.vars f.slots f.heap base with
    | none => simp
    | some status =>
      intro eq
      exact eval_noFault b (e.trans (congrArg some eq))

/-- The single-worker interpreter has no call that can unwind to a fault. -/
theorem noFault : Machine.execute c base n f ≠ .fault s m := by
  induction n generalizing f with
  | zero => simp [Machine.execute]
  | succ n ih =>
    rw [Machine.execute]
    cases e : Machine.step c base f with
    | running => exact ih
    | returned | undefined => simp
    | fault => exact (step_noFault e).elim

/-- Finite traversal of the original labels. -/
def Path (c : Code) (base : Bases) (f w : Frame) :=
  ∃ n, Machine.execute c base n f = .running w

theorem follow (go : Machine.execute c base k f = .running w) (n) :
    Machine.execute c base (k+n) f = Machine.execute c base n w := by
  induction k generalizing f with
  | zero => cases go; simp
  | succ k ih =>
    rw [Nat.succ_add,Machine.execute]
    rw [Machine.execute] at go
    cases e : Machine.step c base f <;> simp only [e] at go ⊢
    · exact ih go
    all_goals cases go

theorem Safe.after {p : Cycle c g} (h : Safe p base f) (go : Machine.execute c base k f = .running w) :
    Safe p base w := by
  constructor
  · intro n; rw [← follow go]; exact h.1 _
  · intro n v at_ label
    exact h.2 _ v ((follow go n).trans at_) label

theorem Path.trans (a : Path c base f g) (b : Path c base g h) : Path c base f h := by
  obtain ⟨i,first⟩ := a
  obtain ⟨j,last⟩ := b
  exact ⟨i+j,(follow first j).trans last⟩

theorem walk (path : Reaches c b label) (eval_ : b.eval c.worker.vars s m base = some result) :
    ∃ n, Machine.execute c base n ⟨label,s,m⟩ = result := by
  induction path with
  | here hit =>
    refine ⟨1,?_⟩
    cases result <;> simp [Machine.execute,Machine.step,hit,eval_]
  | jump hit _ ih =>
    obtain ⟨n,done⟩ := ih
    exact ⟨n+1,by simpa [Machine.execute,Machine.step,hit,Block.eval] using done⟩

end ViveProofs.Renderer.Objects.Bulk
