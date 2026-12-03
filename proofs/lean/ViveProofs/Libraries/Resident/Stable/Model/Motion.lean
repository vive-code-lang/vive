-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- Each output position names its original resident. Equal keys
    keep their relative positions, even after a partially completed merge. -/
structure Tracking (ord : Order α) (lo hi : Nat) (xs ys : Sequence α) (origin : IndexMap) : Prop where
  bounded : ∀ i, Within lo hi i → Within lo hi (origin i)
  outside : ∀ i, ¬Within lo hi i → origin i = i
  distinct : ∀ i j, origin i = origin j → i = j
  residents : ∀ i, ys i = xs (origin i)
  ties : ∀ i j, i < j → ord.le (ys i) (ys j) → ord.le (ys j) (ys i) → origin i < origin j

namespace Tracking

theorem same : Tracking ord lo hi xs xs id :=
  ⟨fun _ h => h,fun _ _ => rfl,fun _ _ h => h,fun _ => rfl,fun _ _ h _ _ => h⟩

theorem compose (a : Tracking ord lo hi xs ys one) (b : Tracking ord lo hi ys zs two) :
    Tracking ord lo hi xs zs (one ∘ two) := by
  refine ⟨fun i h => a.bounded _ (b.bounded i h),?_,fun i j e => b.distinct i j (a.distinct _ _ e),
    fun i => (b.residents i).trans (a.residents _),?_⟩
  · intro i h; simp [b.outside i h,a.outside i h]
  · intro i j lt x y
    have prev := b.ties i j lt x y
    rw [b.residents i,b.residents j] at x y
    exact a.ties _ _ prev x y

theorem extend (a : Tracking ord lo hi xs ys src) (l : first ≤ lo) (r : hi ≤ stop) :
    Tracking ord first stop xs ys src := by
  refine ⟨?_,?_,a.distinct,a.residents,a.ties⟩
  · intro i h
    by_cases yes : Within lo hi i
    · have := a.bounded i yes; unfold Within at *; omega
    · rwa [a.outside i yes]
  · intro i h; exact a.outside i (by unfold Within at *; omega)

theorem order (a : Tracking ord 0 n xs ys src) (sorted : Sorted ord ys n) : Ordered ord xs ys src n :=
  ⟨⟨fun i h => (a.bounded i ⟨Nat.zero_le _,h⟩).2,fun i j _ _ => a.distinct i j⟩,
   fun i _ => a.residents i,sorted,fun i j lt hi rev => a.ties i j lt (sorted i j (Nat.le_of_lt lt) hi) rev⟩

theorem of_ordered (a : Ordered ord xs ys src n) (kept : ∀ i, n ≤ i → ys i = xs i) :
    Tracking ord 0 n xs ys (fun i => if i < n then src i else i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i h; rw [if_pos h.2]; exact ⟨Nat.zero_le _,a.plan.bound _ h.2⟩
  · intro i h; exact if_neg (by unfold Within at h; omega)
  · intro i j eq
    by_cases a_ : i < n <;> by_cases b : j < n <;> simp [a_,b] at eq
    · exact a.plan.unique _ _ a_ b eq
    · have := a.plan.bound _ a_; omega
    · have := a.plan.bound _ b; omega
    · exact eq
  · intro i
    by_cases inside : i < n
    · rw [if_pos inside]; exact a.residents i inside
    · rw [if_neg inside]; exact kept i (by omega)
  · intro i j lt _ rev
    by_cases both : j < n
    · rw [if_pos (show i < n by omega),if_pos both]; exact a.ties _ _ lt both rev
    rw [if_neg both]
    by_cases one : i < n
    · rw [if_pos one]; have := a.plan.bound i one; omega
    · rwa [if_neg one]

end Tracking

structure Motion (ord : Order α) (lo hi : Nat) (xs ys : Sequence α) : Prop where
  edits : Edits lo hi xs ys
  positions : ∃ src, Tracking ord lo hi xs ys src

namespace Motion

theorem same : Motion ord lo hi xs xs := ⟨.same,id,.same⟩

theorem trans (h : Motion ord lo hi xs ys) (g : Motion ord lo hi ys zs) : Motion ord lo hi xs zs := by
  obtain ⟨one,a⟩ := h.positions
  obtain ⟨two,b⟩ := g.positions
  exact ⟨h.edits.trans g.edits,one ∘ two,a.compose b⟩

theorem extend (h : Motion ord lo hi xs ys) (l : first ≤ lo) (r : hi ≤ stop) : Motion ord first stop xs ys := by
  obtain ⟨src,a⟩ := h.positions
  exact ⟨h.edits.extend l r,src,a.extend l r⟩

theorem source (h : Motion ord lo hi xs ys) (inside : Within lo hi i) : ∃ k, Within lo hi k ∧ ys i = xs k := by
  obtain ⟨src,a⟩ := h.positions
  exact ⟨src i,a.bounded i inside,a.residents i⟩

theorem stable (h : Motion ord 0 n xs ys) (sorted : Sorted ord ys n) : SortedStable ord xs ys n := by
  obtain ⟨src,a⟩ := h.positions
  exact ⟨src,a.order sorted⟩

end Motion

end ViveProofs.Libraries.Resident.Stable
