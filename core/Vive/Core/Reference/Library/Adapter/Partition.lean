-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Proof

/-! Combine branch-specific symbolic proofs into one uniform budget.
    Each branch already holds for every sufficient instruction count. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

structure Plan (P : Nat → Nat → Prop) where
  cost : Cost
  proves : ∀ n fuel, cost.bound n ≤ fuel → P n fuel

variable {I : Type} {P : I → Nat → Nat → Prop}

private def Plan.combine (check : (i : I) → Option (Plan (P i))) :
    (all : List I) → Option (Plan (fun n fuel => ∀ i ∈ all, P i n fuel))
  | [] => some ⟨⟨0,0⟩,by simp⟩
  | i::is => do
    let a ← check i
    let b ← combine check is
    return ⟨a.cost.join b.cost,fun n fuel le j member => by
      rcases List.mem_cons.mp member with e | tail
      · subst j; exact a.proves n fuel (Nat.le_trans (Cost.left ..) le)
      · exact b.proves n fuel (Nat.le_trans (Cost.right ..) le) j tail⟩

@[nospecialize] def Plan.partition (all : List I) (covers : ∀ i, i ∈ all)
    (check : (i : I) → Option (Plan (P i))) : Option (Plan (fun n fuel => ∀ i, P i n fuel)) := do
  let p ← Plan.combine check all
  return ⟨p.cost,fun n fuel h i => p.proves n fuel h i (covers i)⟩

end Vive.Core.Reference.Library.Adapter
