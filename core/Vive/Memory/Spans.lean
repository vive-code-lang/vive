-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Check

/-! Separation, splitting and reborrowing of allocation-relative cell spans. -/
namespace Vive.Memory

namespace Span

variable {α : Type}

theorem disjoint_addr_ne {a b : Span α} (hd : a.disjoint b) {i j : Nat}
    (hi : i < a.len) (hj : j < b.len) : a.addr i ≠ b.addr j := by
  intro heq
  have ha : a.alloc = b.alloc := congrArg Prod.fst heq
  have ho : a.start + i = b.start + j := congrArg Prod.snd heq
  simp [disjoint, ha] at hd
  omega

/-- The interval test is exact, including empty views strictly inside another view. -/
theorem disjoint_iff [DecidableEq α] {a b : Span α} : a.disjoint b ↔
    ∀ i j, i < a.len → j < b.len → a.addr i ≠ b.addr j := by
  constructor
  · exact fun hd _ _ hi hj => disjoint_addr_ne hd hi hj
  · intro apart
    by_cases hd : a.disjoint b
    · exact hd
    exfalso
    unfold disjoint at hd
    have ha : a.alloc = b.alloc := by
      by_cases same : a.alloc = b.alloc
      · exact same
      · exact (hd (.inl same)).elim
    simp [ha] at hd
    by_cases h : a.start ≤ b.start
    · apply apart (b.start - a.start) 0 (by omega) (by omega)
      simp [addr, ha] <;> omega
    · apply apart 0 (a.start - b.start) (by omega) (by omega)
      simp [addr, ha] <;> omega

theorem addr_within {child parent : Span α} (h : child.within parent) {i : Nat}
    (hi : i < child.len) : ∃ j, j < parent.len ∧ child.addr i = parent.addr j := by
  obtain ⟨ha, hs, he⟩ := h
  refine ⟨child.start - parent.start + i, by omega, ?_⟩
  simp [addr, ha] <;> omega

theorem within_fits {child parent : Span} {sizes : Layout} (h : child.within parent)
    (hp : parent.fits sizes) : child.fits sizes := by
  obtain ⟨ha, _, he⟩ := h
  unfold fits at *
  rw [ha]
  cases hs : sizes[parent.alloc]? <;> simp [hs] at * <;> omega

theorem disjoint_subspans {a b c d : Span α} (hd : a.disjoint b)
    (hc : c.within a) (he : d.within b) : c.disjoint d := by
  obtain ⟨hca, hcstart, hcend⟩ := hc
  obtain ⟨hdb, hdstart, hdend⟩ := he
  unfold disjoint at *
  rw [hca, hdb]
  rcases hd with different | gaps
  · exact .inl different
  · right
    omega

def split? (s : Span) (cut : Nat) : Option (Span × Span) :=
  if cut ≤ s.len then
    some (⟨s.alloc, s.start, cut⟩, ⟨s.alloc, s.start + cut, s.len - cut⟩)
  else none

theorem split?_sound {s left right : Span} {cut : Nat}
    (h : s.split? cut = some (left, right)) :
    left.within s ∧ right.within s ∧ left.disjoint right ∧ left.len + right.len = s.len := by
  unfold split? at h
  split at h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h
  simp [within, disjoint] <;> omega

theorem split?_disjoint {s left right : Span} {cut : Nat}
    (h : s.split? cut = some (left, right)) : left.disjoint right :=
  (split?_sound h).2.2.1

end Span

theorem Loan.compatible_reborrow {a b c d : Loan α} (hab : a.compatible b)
    (hc : c.reborrow a) (hd : d.reborrow b) : c.compatible d := by
  rcases hab with sep | ⟨ha, hb⟩
  · exact Or.inl (Span.disjoint_subspans sep hc.1 hd.1)
  · exact Or.inr ⟨hc.2.resolve_left (by simp [ha]), hd.2.resolve_left (by simp [hb])⟩

end Vive.Memory
