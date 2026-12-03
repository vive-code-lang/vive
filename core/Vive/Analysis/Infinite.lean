-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! An infinite execution is a single consistent sequence of successors.
    A set of states with an available next step in that set witnesses
    a sequence even for a nondeterministic relation. -/
namespace Vive.Analysis

def Infinite (step : α → α → Prop) (start : α) : Prop :=
  ∃ run : Nat → α, run 0 = start ∧ ∀ n, step (run n) (run (n+1))

theorem Infinite.tail (d : Infinite step s) : ∃ t, step s t ∧ Infinite step t := by
  obtain ⟨run,rfl,next⟩ := d
  exact ⟨run 1,next 0,fun n => run (n+1),rfl,fun n => next (n+1)⟩

theorem Infinite.coinduct {live : α → Prop} (initial : live s)
    (more : ∀ t, live t → ∃ u, step t u ∧ live u) : Infinite step s := by
  let choose (t : {v // live v}) := more t.val t.property
  let next (t : {v // live v}) : {v // live v} :=
    ⟨Classical.choose (choose t), (Classical.choose_spec (choose t)).2⟩
  let stream : Nat → {v // live v} := Nat.rec ⟨s,initial⟩ (fun _ t => next t)
  exact ⟨fun n => (stream n).val, rfl, fun n => (Classical.choose_spec (choose (stream n))).1⟩

end Vive.Analysis
