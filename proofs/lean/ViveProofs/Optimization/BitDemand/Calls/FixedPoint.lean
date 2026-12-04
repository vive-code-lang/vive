-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Stabilization

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (OutputUse)

private theorem publish_idle (h : Grants r msg) (ns : List String) : publish (r,ns) msg = (r,ns) := by
  have yes := merge_fixed (h true)
  have no := merge_fixed (h false)
  simp only [returned,requested,Bool.false_eq_true,↓reduceIte] at yes no
  unfold publish
  dsimp only
  rw [yes,no]
  simp

private theorem all_idle (xs : List OutputUse) (h : ∀ msg ∈ xs, Grants r msg) : xs.foldl publish (r,ns) = (r,ns) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,publish_idle (h x (.head _))]
    exact ih (fun _ hit => h _ (.tail _ hit))

theorem Stable.idle (h : Stable net r) (active_ : n ∈ net.active) :
    incoming net r n = (r.inputs,[]) ∧ update net r n = (r.outputs,[]) := by
  have rec_ := h.done n active_
  have first : incoming net r n = (r.inputs,[]) := by
    unfold incoming notify
    rw [merge_fixed rec_.arguments]
    simp
  refine ⟨first,?_⟩
  rw [update,first,←Array.foldl_toList]
  exact all_idle _ (fun _ m => rec_.replies _ (Array.mem_toList.mp m))

private theorem initialBudget (net : Network g) (xs : List String) (r : Round g fs) :
    (xs.foldl (allocate net) r).budget = r.budget + 12*spent net xs := by
  induction xs generalizing r with
  | nil => simp [spent]
  | cons n xs ih =>
    rw [List.foldl_cons,ih]
    change r.budget + 12*cost net n + 12*spent net xs = r.budget + 12*spent net (n :: xs)
    simp [spent,Nat.mul_add,Nat.add_assoc]

theorem budget (net : Network g) (fs : Vive.Core.BitDemand.Formals) :
    (begin net fs).budget = 12*spent net net.active.toList := by
  simp [begin,initialBudget]

/-- The charge includes every successful visit. An exhausted
trace is the prefix that fits immediately before the next charge
would exceed the production budget. -/
theorem bounded (names : WordFacts.Feedback.Unique g) (root : String) (fs : Vive.Core.BitDemand.Formals) :
    let net := selected g root
    let start := begin net fs
    let outcome := stabilize net start
    ∃ xs, Trace net start xs outcome ∧ Accounted net xs (12*spent net net.active.toList) outcome := by
  dsimp only
  obtain ⟨xs,trace⟩ := terminates _ (charged (root := root) names) (begin (selected g root) fs)
  exact ⟨xs,trace,by rw [←budget _ fs]; exact trace.accounted⟩

end ViveProofs.Optimization.BitDemand.Calls
