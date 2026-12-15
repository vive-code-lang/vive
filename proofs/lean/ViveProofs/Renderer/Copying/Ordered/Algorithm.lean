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
    (transfer : op = Routine.disjoint ∨ op = .move) (req : Requires ⟨r.whole,op⟩) :
    Corresponds r (some [⟨r.whole,op⟩]) (original (α := α) r w k) := by
  have legal := Safe.whole req
  refine ⟨_,rfl,Fitted.cons legal .empty,fun heap => ?_⟩
  rw [legal.run bound,independent alone count]
  rcases transfer with rfl | rfl <;> rfl

private theorem uniform (one : r.distance = 1) (unit : w = 1) (nonempty : 0 < r.n)
    (count : k*w = r.n) :
    Corresponds r (some [⟨r.whole,.fill (if r.reverse then r.n-1 else 0)⟩])
      (original (α := α) r w k) := by
  let offset := if r.reverse then r.n-1 else 0
  have fit : offset < r.n := by unfold offset; split <;> omega
  have legal : Safe r ⟨r.whole,.fill offset⟩ := .whole fit
  refine ⟨_,rfl,Fitted.cons legal .empty,fun heap => ?_⟩
  refine Prefix.unique ?_ (periodic (by omega) count)
  have span : 0+r.n ≤ r.n := by omega
  constructor
  · intro i hi
    have inside : Inside r.n r.dst (r.point r.dst i) := by
      simpa [Region.part] using physical (dst := r.dst) span hi
    change (if Inside r.n r.dst (r.point r.dst i) then heap (r.src+offset) else _) = _
    rw [if_pos inside]
    simp [repeated,input,one,Nat.mod_one,Region.point,offset]
  · intro x free
    have outside : ¬Inside r.n r.dst x := by
      intro hit
      obtain ⟨i,hi,eq⟩ := fromPhysical (dst := r.dst) span (by simpa [Region.part] using hit)
      exact free _ (by omega) eq.symm
    change (if Inside r.n r.dst x then _ else heap x) = _
    rw [if_neg outside]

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

private theorem gap (src : r.src < 2^64) (dst : r.dst < 2^64) :
    displacement r = max (r.dst-r.src) (r.src-r.dst) := by
  unfold displacement
  split
  · rw [delta dst (by omega)]
    omega
  · rw [delta src (by omega)]
    omega

theorem distance (src : r.src < 2^64) (dst : r.dst < 2^64) (pos : 0 < r.distance) :
    displacement r = r.distance := by
  rw [gap src dst]
  unfold Region.distance at *
  split <;> rename_i h <;> simp [h] at pos <;> omega

theorem algorithm (bound : r.n < 2^64) (src : r.src < 2^64) (dst : r.dst < 2^64)
    (positive : 0 < w) (width : w ≤ 8) (count : k*w = r.n) :
    Corresponds r (schedule positions r w) (original (α := α) r w k) := by
  unfold schedule
  simp only [Bool.or_eq_true,beq_iff_eq,bind,Option.bind]
  by_cases same : r.dst = r.src ∨ r.n = 0
  · rw [if_pos same]
    exact ⟨[],rfl,.empty,fun heap => (idle same count heap).symm⟩
  rw [if_neg same]
  have separate : displacement r ≥ r.n ↔ Disjoint r.n r.src r.dst := by
    rw [gap src dst]
    unfold Disjoint
    omega
  by_cases apart : displacement r ≥ r.n
  · rw [if_pos apart]
    have disjoint := separate.mp apart
    exact whole bound (disjoint.imp_right Or.inl) count (.inl rfl) disjoint
  · rw [if_neg apart]
    have near := mt separate.mpr apart
    by_cases move : r.reverse = decide (r.dst > r.src)
    · rw [if_pos move]
      exact whole bound (directed move) count (.inr rfl) trivial
    · rw [if_neg move]
      have close := hazard (fun h => same (.inl h)) move near
      rw [distance src dst close.1]
      by_cases byte : r.distance = 1 ∧ w = 1
      · rw [if_pos byte]
        have start : (context r w r.distance 0).get positions.first =
            some (if r.reverse then r.n-1 else 0) := by
          rw [byte.1]
          exact first bound (show 1 ≤ r.n by omega)
        rw [start]
        exact uniform byte.1 byte.2 (by omega) count
      · rw [if_neg byte]
        by_cases sized : doubles r w r.distance
        · exact doubled bound close.1 (Nat.le_of_lt close.2) sized count
        · rw [dependent,if_neg sized]
          exact consecutive bound positive width count

end ViveProofs.Renderer.Copying.Ordered
