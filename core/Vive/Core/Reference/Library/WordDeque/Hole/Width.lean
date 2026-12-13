-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Index

/-! Inserting a vacant run of arbitrary width into a circular
    sequence yields a movable gap. A single resident crosses the gap
    as either endpoint advances. The proof covers width one and
    the holes left by a drained interval. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
variable {v : Ring α}
def spaced (v : Ring α) (w k i : Nat) :=
  if i < k then v.items[i]? else if i < k+w then none else v.items[i-w]?
def spread (v : Ring α) (w k : Nat) : Image α := ⟨v.cap,v.len,fun p => v.spaced w k (v.offset p)⟩

theorem Valid.spread_read (h : v.Valid) (w k) (lt : i < v.cap) :
    (v.spread w k).cell (v.pos i) = v.spaced w k i := by simp [spread,h.index lt]

private theorem stable (v : Ring α) (x : i ≠ k) (y : i ≠ k+w) : v.spaced w k i = v.spaced w (k+1) i := by
  have a : i < k ↔ i < k+1 := by omega
  have b : i < k+w ↔ i < k+1+w := by omega
  simp only [spaced,a,b]

theorem Valid.gap_low (h : v.Valid) (pos : 0 < w) (lt : k+w < v.cap) :
    (v.spread w k).cell (v.pos k) = none ∧ (v.spread w k).cell (v.pos (k+w)) = v.items[k]? := by
  rw [h.spread_read _ _ (by omega),h.spread_read _ _ lt]
  simp [spaced,pos,show ¬k+w<k by omega]

theorem Valid.gap_high (h : v.Valid) (pos : 0 < w) (lt : k+w < v.cap) :
    (v.spread w (k+1)).cell (v.pos (k+w)) = none ∧ (v.spread w (k+1)).cell (v.pos k) = v.items[k]? := by
  rw [h.spread_read _ _ lt,h.spread_read _ _ (by omega)]
  simp [spaced,show ¬k+w<k+1 by omega]

private theorem crossing (h : v.Valid) {x y : Image α} (cx : x.cap = v.cap) (cy : y.cap = v.cap)
    (count : x.count = y.count) (a : i < v.cap) (b : j < v.cap)
    (gone : y.cell (v.pos i) = none) (transferred : y.cell (v.pos j) = x.cell (v.pos i))
    (same : ∀ p < v.cap, p ≠ i → p ≠ j → x.cell (v.pos p) = y.cell (v.pos p)) :
    (x.move (v.pos i) (v.pos j)).storage = y.storage := by
  apply h.same
  · exact cx
  · exact cy
  · exact count
  · intro p le
    rw [h.moved a b le]
    by_cases dest : j = p
    · rw [if_pos dest,←dest,transferred]
    rw [if_neg dest]
    by_cases src : i = p
    · rw [if_pos src,←src,gone]
    · rw [if_neg src,same p le (Ne.symm src) (Ne.symm dest)]

theorem Valid.gap_right (h : v.Valid) (pos : 0 < w) (lt : k+w < v.cap) :
    ((v.spread w k).move (v.pos (k+w)) (v.pos k)).storage = (v.spread w (k+1)).storage := by
  obtain ⟨gone,placed⟩ := h.gap_high pos lt
  have old := (h.gap_low pos lt).2
  refine crossing h rfl rfl rfl lt (by omega) gone (placed.trans old.symm) ?_
  intro i a right left
  rw [h.spread_read _ _ a,h.spread_read _ _ a,stable _ left right]

theorem Valid.gap_left (h : v.Valid) (pos : 0 < w) (lt : k+w < v.cap) :
    ((v.spread w (k+1)).move (v.pos k) (v.pos (k+w))).storage = (v.spread w k).storage := by
  obtain ⟨gone,placed⟩ := h.gap_low pos lt
  have old := (h.gap_high pos lt).2
  refine crossing h rfl rfl rfl (by omega) lt gone (placed.trans old.symm) ?_
  intro i a left right
  rw [h.spread_read _ _ a,h.spread_read _ _ a,stable _ left right]

theorem Valid.spread_end (h : v.Valid) (w) : (v.spread w v.len).storage = v.image.storage := by
  apply h.same
  · rfl
  · rfl
  · rfl
  · intro i lt
    rw [h.spread_read _ _ lt,h.indexed lt,spaced]
    by_cases le : i < v.len
    · rw [if_pos le]
    have missing : v.items[i]? = none := getElem?_neg _ _ le
    rw [if_neg le,missing]
    split
    · rfl
    · apply getElem?_neg; unfold len at *; omega

theorem Valid.spread_start (h : v.Valid) (fit : v.len+w ≤ v.cap) :
    (v.spread w 0).storage = (v.shift w v.items).image.storage := by
  apply h.same
  · rfl
  · rfl
  · rfl
  · intro i lt
    rw [h.spread_read _ _ lt,h.shifted (by omega) lt,spaced,Cycle.distance]
    by_cases ok : i < w
    · have missing : v.items[v.cap+i-w]? = none := getElem?_neg _ _ (by unfold len at fit; omega)
      simp [ok,Nat.not_le.mpr ok,missing]
    · simp [ok,Nat.le_of_not_gt ok]

end Ring

end Vive.Core.Reference.Library.WordDeque
