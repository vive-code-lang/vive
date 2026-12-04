-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered.Small
import ViveProofs.Renderer.Copying.Ordered.Grow

/-! Dispatch by aliasing and traversal direction. This relates the
    temporary, memmove and periodic-copy paths to the same ordered
    sequence of complete element snapshots. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

variable {r : Region} {k w : Nat}

private theorem idle (same : r.dst = r.src ∨ r.n = 0) (count : k*w = r.n) (heap : Bytes α) :
    original r w k heap = heap := by
  have alone : r.independent := by
    unfold Region.independent Region.distance
    split <;> omega
  rw [independent alone count]
  funext i
  unfold Transfer.snapshot Region.whole
  dsimp
  split
  · congr 1; omega
  · rfl

private theorem whole (bound : r.n < 2^64) (alone : r.independent) (count : k*w = r.n)
    (req : Requires ⟨r.whole,op⟩) :
    Corresponds r (some [⟨r.whole,op⟩]) (original (α := α) r w k) := by
  have legal := Safe.whole req
  exact ⟨_,rfl,Fitted.cons legal .empty,fun heap => (legal.effect bound heap).trans (independent alone count).symm⟩

private theorem directed (safe : r.reverse = decide (r.dst > r.src)) : r.independent := by
  unfold Region.independent Region.distance
  simp only [safe,decide_eq_true_eq]
  split <;> omega

private theorem hazard (diff : r.dst ≠ r.src) (bad : r.reverse ≠ decide (r.dst > r.src))
    (near : ¬Disjoint r.n r.src r.dst) : 0 < r.distance ∧ r.distance < r.n := by
  unfold Disjoint at near
  unfold Region.distance
  cases h : r.reverse <;> simp [h] at bad ⊢ <;> omega

private theorem delta (small : a < 2^64) (order : b ≤ a) :
    (a.toUInt64-b.toUInt64).toNat = a-b := by
  have exact_ : (a-b).toUInt64 = a.toUInt64-b.toUInt64 := UInt64.ofNat_sub order
  rw [←exact_,UInt64.toNat_ofNat_of_lt' (show a-b < 2^64 by omega)]

theorem distance (src : r.src < 2^64) (dst : r.dst < 2^64) (pos : 0 < r.distance) :
    displacement r = r.distance := by
  unfold displacement Region.distance at *
  split <;> rename_i h
  · simp [h] at pos
    exact delta src (by omega)
  · simp [h] at pos
    exact delta dst (by omega)

private theorem crossed (bound : r.n < 2^64) (src : r.src < 2^64) (dst : r.dst < 2^64)
    (positive : 0 < w) (width : w ≤ 8) (count : k*w = r.n)
    (close : 0 < r.distance ∧ r.distance < r.n) :
    Corresponds r (dependent positions r w (displacement r)) (original (α := α) r w k) := by
  rw [distance src dst close.1]
  by_cases sized : r.distance ≥ w
  · exact doubled bound close.1 (Nat.le_of_lt close.2) sized count
  · rw [dependent,if_neg sized]
    exact consecutive bound positive width (by simpa using count) (count ▸ Nat.le_mul_of_pos_right _ positive)

theorem algorithm (bound : r.n < 2^64) (src : r.src < 2^64) (dst : r.dst < 2^64)
    (positive : 0 < w) (width : w ≤ 8) (count : k*w = r.n)
    (aliases : overlap = false ↔ Disjoint r.n r.src r.dst) :
    Corresponds r (schedule positions r w (some overlap)) (original (α := α) r w k) := by
  unfold schedule
  simp only [Bool.or_eq_true,beq_iff_eq,bind,Option.bind]
  by_cases same : r.dst = r.src ∨ r.n = 0
  · rw [if_pos same]
    exact ⟨[],rfl,.empty,fun heap => (idle same count heap).symm⟩
  rw [if_neg same]
  cases overlap
  · have apart := aliases.mp rfl
    have alone : r.independent := apart.imp_right Or.inl
    exact whole bound alone count apart
  · have near : ¬Disjoint r.n r.src r.dst := fun hit => Bool.noConfusion (aliases.mpr hit)
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    by_cases move : r.reverse = decide (r.dst > r.src)
    · rw [if_pos move]
      exact whole bound (directed move) count trivial
    · rw [if_neg move]
      exact crossed bound src dst positive width count (hazard (fun h => same (.inl h)) move near)

end ViveProofs.Renderer.Copying.Ordered
