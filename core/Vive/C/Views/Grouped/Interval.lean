-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Grouped.Address

/-! The adjacent result objects partition their combined range. A
    view is disjoint from that range exactly when it is disjoint
    from every result object. The proof includes unaligned starts. -/
namespace Vive.C.Views.Grouped
open Core.ByteRanges
variable {g : Grouped} {a : Addresses} (h : Layout g a rev)

abbrev Apart (v b : View) := v.loan.span.disjoint b.loan.span

private theorem apart (v b : View) : Apart v b ↔
    v.size.toNat = 0 ∨ b.size.toNat = 0 ∨ v.base.toNat + v.size.toNat ≤ b.base.toNat ∨ b.base.toNat + b.size.toNat ≤ v.base.toNat := by
  simp [Apart,View.loan,Memory.Span.disjoint]

include h in
theorem Layout.word (hi : i < g.count) : (resultAt (a.result i)).fits := by
  have hw := h.address i hi
  have pos := h.first
  have end_ := h.bound
  have inside := (indexed g rev i hi).1
  right
  constructor
  · intro e
    change a.result i = 0 at e
    simp [e] at hw
    omega
  · change (a.result i).toNat + 8 ≤ UInt64.size
    omega

include h in
theorem Layout.disjoint (hi : i < g.count) (hj : j < g.count) (distinct : i ≠ j) :
    Region.apart a (.result i) (.result j) := by
  have n := h.address i hi
  have m := h.address j hj
  have diff : g.index rev i ≠ g.index rev j := by
    intro same
    exact distinct ((indexed g rev i hi).2.symm.trans (same ▸ (indexed g rev j hj).2))
  change Apart (resultAt (a.result i)) (resultAt (a.result j))
  rw [apart]
  change 8 = 0 ∨ 8 = 0 ∨ (a.result i).toNat + 8 ≤ (a.result j).toNat ∨ (a.result j).toNat + 8 ≤ (a.result i).toNat
  omega

include h in
theorem Layout.separate (v : View) : Apart v (g.block a) ↔ ∀ i < g.count, Apart v (resultAt (a.result i)) := by
  have all (s : UInt64) : Apart v (resultAt s) ↔
      v.size.toNat = 0 ∨ v.base.toNat + v.size.toNat ≤ s.toNat ∨ s.toNat + 8 ≤ v.base.toNat := by
    simp [apart,resultAt]
  simp only [all]
  rw [apart,h.width]
  change (v.size.toNat = 0 ∨ 8*g.count = 0 ∨ v.base.toNat + v.size.toNat ≤ (g.base a).toNat ∨
    (g.base a).toNat + 8*g.count ≤ v.base.toNat) ↔ _
  constructor
  · intro sep i hi
    have ptr := h.address i hi
    have bound := (indexed g rev i hi).1
    omega
  · intro sep
    -- Select the result containing the first common byte if there is one.
    let pos := (v.base.toNat - (g.base a).toNat) / 8
    by_cases hit : pos < g.count
    · obtain ⟨bound,eq⟩ := indexed g rev pos hit
      have ptr := h.address _ bound
      rw [eq] at ptr
      have missing := sep _ bound
      rw [ptr] at missing
      dsimp only [pos] at missing
      omega
    · dsimp only [pos] at hit
      omega

theorem member {v : Region} : v ∈ g.regions ↔ v = g.view ∨ ∃ i, i < g.count ∧ v = .result i := by
  simp [regions,eq_comm]

include h in
theorem Layout.admitted : Admitted a g.regions ↔ (g.view.range a).fits ∧ Apart (g.view.range a) (g.block a) := by
  rw [h.separate]
  constructor
  · intro yes
    have present : g.view ∈ g.regions := member.mpr (.inl rfl)
    refine ⟨yes.fits _ present,fun i hi => ?_⟩
    have result : Region.result i ∈ g.regions := member.mpr (.inr ⟨i,hi,rfl⟩)
    exact Region.apart.symm (yes.separate _ result _ present (by simp [view]) rfl)
  · rintro ⟨range_,sep⟩
    constructor
    · intro v hv
      rcases member.mp hv with rfl | ⟨i,hi,rfl⟩
      · exact range_
      · exact h.word hi
    · intro u hu v hv diff _
      rcases member.mp hu with rfl | ⟨i,hi,rfl⟩ <;> rcases member.mp hv with rfl | ⟨j,hj,rfl⟩
      · exact (diff rfl).elim
      · exact sep _ hj
      · exact Region.apart.symm (sep _ hi)
      · exact h.disjoint hi hj (fun e => diff (congrArg Region.result e))

end Vive.C.Views.Grouped
