-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Motion

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- The source position of a resident in a reversed interval. -/
def reflect (lo hi i : Nat) := if lo ≤ i ∧ i < hi then lo+hi-1-i else i

namespace Reflect

theorem empty (short : hi ≤ lo+1) : reflect lo hi = id := by
  funext i
  simp only [reflect,id_eq]
  split <;> omega

theorem inside (h : Within lo hi i) : Within lo hi (reflect lo hi i) := by
  unfold reflect Within at *; split <;> omega

theorem outside (h : ¬Within lo hi i) : reflect lo hi i = i := if_neg h

theorem twice (lo hi i) : reflect lo hi (reflect lo hi i) = i := by
  simp only [reflect]; repeat' first | omega | split

theorem crossed (up : i < j) (down : reflect lo hi j ≤ reflect lo hi i) :
    Within lo hi (reflect lo hi j) ∧ Within lo hi (reflect lo hi i) ∧ reflect lo hi j < reflect lo hi i := by
  unfold Within
  simp only [reflect] at down ⊢
  split at down <;> split at down <;> simp_all <;> omega

theorem peel {xs : Sequence α} (wide : lo+1 < hi) : swap xs lo (hi-1) ∘ reflect (lo+1) (hi-1) = xs ∘ reflect lo hi := by
  funext i
  change xs (exchange lo (hi-1) (reflect (lo+1) (hi-1) i)) = xs (reflect lo hi i)
  apply congrArg
  simp only [reflect,exchange]
  repeat' first | omega | split

theorem edits (xs : Sequence α) (lo hi : Nat) : Edits lo hi xs (xs ∘ reflect lo hi) := by
  by_cases short : hi ≤ lo+1
  · rw [empty short]; exact .same
  rw [← peel (xs := xs) (show lo+1 < hi by omega)]
  exact .next ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    ((edits (swap xs lo (hi-1)) (lo+1) (hi-1)).extend (by omega) (by omega))
termination_by hi-lo
decreasing_by omega

theorem ordered (desc : NaturalRun.Chain ord xs true lo hi) : OrderedRange ord lo hi (xs ∘ reflect lo hi) := by
  intro i j h le g
  by_cases eq : i = j
  · subst j; exact ord.refl _
  have hi_ := inside (show Within lo hi i from ⟨h,by omega⟩)
  have hj := inside (show Within lo hi j from ⟨by omega,g⟩)
  have strict : reflect lo hi j < reflect lo hi i := by simp only [reflect]; split <;> split <;> omega
  exact (desc _ _ hj.1 strict hi_.2).1

theorem motion (desc : NaturalRun.Chain ord xs true lo hi) (same : ys = xs ∘ reflect lo hi)
    (e : Edits lo hi xs ys) : Motion ord lo hi xs ys := by
  refine ⟨e,reflect lo hi,fun _ h => inside h,fun _ h => outside h,?_,fun i => congrFun same i,?_⟩
  · intro i j eq; simpa only [twice] using congrArg (reflect lo hi) eq
  · intro i j lt _ rev
    by_cases asc : reflect lo hi i < reflect lo hi j
    · exact asc
    · obtain ⟨a,b,k⟩ := crossed lt (show reflect lo hi j ≤ reflect lo hi i by omega)
      have strict := desc _ _ a.1 k b.2
      rw [same] at rev
      exact (strict.2 rev).elim

end Reflect

end ViveProofs.Libraries.Resident.Stable
