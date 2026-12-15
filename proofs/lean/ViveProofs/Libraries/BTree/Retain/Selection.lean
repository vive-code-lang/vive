-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Choice

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

/-- Original rank of the j-th survivor of a prefix. -/
def rank (f : Choice) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,j => if j < kept f k then rank f k j else k

structure Selection (f : Choice) (k : Nat) : Prop where
  count : kept f k ≤ k
  live : ∀ j, j < kept f k → rank f k j < k ∧ (f (rank f k j)).isSome
  before : ∀ i j, i < j → j < kept f k → rank f k i < rank f k j
  covers : ∀ i, i < k → (f i).isSome → ∃ j, j < kept f k ∧ rank f k j = i

namespace Selection

theorem exact_ (f : Choice) (k : Nat) : Selection f k := by
  induction k with
  | zero => exact ⟨by simp [kept],by simp [kept],by simp [kept],by simp⟩
  | succ k ih =>
    have size : kept f k ≤ kept f (k+1) ∧ kept f (k+1) ≤ kept f k+1 := by
      cases eq : f k <;> simp [kept,eq]
    refine ⟨by have := ih.count; omega,?_,?_,?_⟩
    · intro j low
      by_cases old : j < kept f k
      · obtain ⟨small,yes⟩ := ih.live j old
        rw [rank,if_pos old]
        exact ⟨by omega,yes⟩
      rw [rank,if_neg old]
      cases eq : f k with
      | none => simp [kept,eq,old] at low
      | some _ => exact ⟨by omega,rfl⟩
    · intro i j lt low
      have first : i < kept f k := by omega
      by_cases both : j < kept f k
      · simpa only [rank,if_pos first,if_pos both] using ih.before i j lt both
      simpa only [rank,if_pos first,if_neg both] using (ih.live i first).1
    · intro i low yes
      by_cases eq : i=k
      · subst i
        exact ⟨kept f k,by simp [kept,yes],by simp [rank]⟩
      obtain ⟨j,old,picked⟩ := ih.covers i (by omega) yes
      exact ⟨j,by omega,by simp [rank,old,picked]⟩

theorem unique (h : Selection f k) (a : i < kept f k) (b : j < kept f k)
    (eq : rank f k i = rank f k j) : i=j := by
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · have := h.before i j lt b; omega
  · exact same
  · have := h.before j i gt a; omega

end Selection

/-- Ending a predicate early keeps every unvisited binding. -/
def complete (v : Arena) (f : Choice) (k : Nat) : Choice := fun i => if i < k then f i else some (v.value i)

theorem complete_prefix (v : Arena) (f : Choice) (k : Nat) (ok : j ≤ k) :
    scan v (complete v f k) j = scan v f j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [scan,scan,ih (by omega),complete,if_pos (show j < k by omega)]

theorem keep_suffix (v : Arena) (f : Choice) (prior : k ≤ j) (live : j < v.n) :
    let g := complete v f k
    scan v g (j+1) = (scan v g j).keep v j := by
  let g := complete v f k
  have choice : g j = some (v.value j) := by simp [g,complete,Nat.not_lt.mpr prior]
  have hit := (Prefix.scanned v g (Nat.le_of_lt live)).holds live (Nat.le_refl _)
  change scan v g (j+1) = _
  rw [scan,choice,State.decide,State.unchanged hit]

theorem complete_same (v : Arena) (f : Choice) (prior : k ≤ j) (end_ : j ≤ v.n) :
    let u := scan v f k
    let t := scan v (complete v f k) j
    t.n = u.n ∧ t.cells = u.cells ∧ t.free = u.free ∧ t.removed = u.removed := by
  induction j with
  | zero => have : k=0 := by omega
            subst k; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ j ih =>
    by_cases first : j+1 = k
    · subst k; simp [complete_prefix]
    rw [keep_suffix v f (show k ≤ j by omega) (show j < v.n by omega)]
    exact ih (by omega) (by omega)

end Retain

end ViveProofs.Libraries.BTree
