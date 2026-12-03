-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Region

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

namespace NaturalRun

/-- Only a strictly descending run may be reversed stably. -/
def before (ord : Order α) (back : Bool) (x y : α) :=
  if back then ord.le y x ∧ ¬ord.le x y else ord.le x y

theorem trans (a : before ord back x y) (b : before ord back y z) : before ord back x z := by
  cases back with
  | false => exact ord.trans a b
  | true => exact ⟨ord.trans b.1 a.1,fun le => a.2 (ord.trans le b.1)⟩

def Chain (ord : Order α) (data : Sequence α) (back : Bool) (lo stop : Nat) :=
  ∀ i j, lo ≤ i → i < j → j < stop → before ord back (data i) (data j)

theorem Chain.short (small : stop ≤ lo+1) : Chain ord data back lo stop := by
  intro i j a b c
  omega

theorem Chain.next (chain : Chain ord data back lo k) (last : before ord back (data (k-1)) (data k)) :
    Chain ord data back lo (k+1) := by
  intro i j a b c
  by_cases old : j < k
  · exact chain i j a b old
  rw [show j = k by omega]
  by_cases prev : i = k-1
  · rwa [prev]
  · exact trans (chain i (k-1) a (by omega) (by omega)) last

def position (lo stop : Nat) (back : Bool) (i : Nat) := if back then stop-1-(i-lo) else i

theorem position_in (a : In lo stop i) : In lo stop (position lo stop back i) := by
  unfold position In at *; split <;> omega

theorem order (chain : Chain ord data back lo stop) :
    Run (original ord data) (position lo stop back) lo stop := by
  refine ⟨fun _ h => position_in h,?_,?_⟩
  · intro i j a b eq
    cases back <;> simp [position] at eq <;> unfold In at * <;> omega
  · intro i j bound l end_
    by_cases eq : i = j
    · subst j; exact (original ord data).refl _
    cases back with
    | false => exact ⟨chain i j bound (by omega) end_,fun _ => l⟩
    | true =>
      let n := position lo stop true i
      let m := position lo stop true j
      have ne := position_in (back := true) (show In lo stop i from ⟨bound,by omega⟩)
      have me := position_in (back := true) (show In lo stop j from ⟨by omega,end_⟩)
      have lt : m < n := by simp [m,n,position]; omega
      have comparison := chain m n me.1 lt ne.2
      exact ⟨comparison.1,fun rev => (comparison.2 rev).elim⟩

structure Span (ord : Order α) (data : Sequence α) (lo hi cut : Nat) (back : Bool) : Prop where
  length : min (lo+2) hi ≤ cut
  limit : cut ≤ hi
  reversal : back = true → lo+1 < cut
  chain : Chain ord data back lo cut
  maximal : cut < hi → ¬before ord back (data (cut-1)) (data cut)

theorem Span.short (small : hi ≤ lo+1) : Span ord data lo hi hi false :=
  ⟨Nat.min_le_right ..,Nat.le_refl _,by simp,.short small,by omega⟩

theorem Span.lower (h : Span ord data lo hi cut back) (region : lo ≤ hi) : lo ≤ cut := by
  have := h.length; omega

theorem Span.active (h : Span ord data lo hi cut back) (nonempty : lo < hi) : lo < cut := by
  have := h.length; omega

end NaturalRun

end ViveProofs.Libraries.Resident.Stable
