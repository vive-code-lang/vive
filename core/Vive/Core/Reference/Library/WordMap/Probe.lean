-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Model

/-! The probe stops within one circuit. A vacant terminal slot proves
    absence because every resident is reachable from its home, and an
    occupied terminal slot carries the requested pair. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t : Table} {k : UInt64}

def skip (k : UInt64) : Option Pair → Bool
  | some p => p.key != k
  | none => false

private def stop (t : Table) (k : UInt64) (d : Nat) := !skip k (t.at? (t.pos k d))

/-- Number of nonmatching occupied buckets preceding the result. -/
def depth (t : Table) (k : UInt64) := (List.range t.width).findIdx (stop t k)
def cursor (t : Table) (k : UInt64) := t.pos k (t.depth k)

theorem depth_le (t : Table) (k : UInt64) : t.depth k ≤ t.width := by
  simpa [depth] using List.findIdx_le_length (xs := List.range t.width) (p := stop t k)

theorem pos_lt (d : j < t.width) : t.pos k j < t.width := after_lt (home_lt k (by omega)) d
theorem dist_lt (i : j < t.width) : t.dist k j < t.width := distance_lt (home_lt k (by omega)) i
theorem pos_dist (i : j < t.width) : t.pos k (t.dist k j) = j := after_distance (home_lt k (by omega)) i
theorem dist_pos (d : j < t.width) : t.dist k (t.pos k j) = j := distance_after (home_lt k (by omega)) d

theorem pos_succ (d : j+1 < t.width) : next t.width (t.pos k j) = t.pos k (j+1) :=
  after_succ (home_lt k (by omega)) d

@[simp] theorem start (t : Table) (k : UInt64) : t.pos k 0 = home t.width k := by
  by_cases nz : t.width = 0
  · simp [pos,nz,after]
  · simp [pos,after,home_lt k (show 0 < t.width by omega)]

theorem before (h : d < t.depth k) : ∃ x, t.at? (t.pos k d) = some x ∧ x.key ≠ k := by
  have h' := List.not_of_lt_findIdx (xs := List.range t.width) (p := stop t k) h
  have go : skip k (t.at? (t.pos k d)) = true := by simpa [stop] using h'
  cases e : t.at? (t.pos k d) with
  | none => simp [skip,e] at go
  | some x => exact ⟨x,rfl,by simpa [skip,e] using go⟩

theorem Valid.depth_lt (v : t.Valid) (nz : t.width ≠ 0) (k : UInt64) : t.depth k < t.width := by
  obtain ⟨j,lt,h⟩ := v.vacancy nz
  have inside := dist_lt (k := k) lt
  by_cases past : t.dist k j < t.depth k
  · obtain ⟨_,e,_⟩ := before past
    rw [pos_dist lt,h] at e; contradiction
  · omega

theorem Valid.cursor_lt (v : t.Valid) (nz : t.width ≠ 0) (k : UInt64) : t.cursor k < t.width :=
  pos_lt (v.depth_lt nz k)

theorem Valid.cursor_fit (v : t.Valid) (k : UInt64) : t.cursor k < 2^64 := by
  by_cases nz : t.width = 0
  · simp [cursor,depth,pos,nz,after]
  · exact Nat.lt_trans (v.cursor_lt nz k) v.layout.fits

theorem Valid.cursor_key (v : t.Valid) (e : t.at? (t.cursor k) = some x) : x.key = k := by
  have i := inside e
  have lt : (List.range t.width).findIdx (stop t k) < (List.range t.width).length := by
    simpa [depth] using v.depth_lt (by omega) k
  have h := List.findIdx_getElem (w := lt)
  have out : stop t k (t.depth k) = true := by simpa [depth] using h
  change (!skip k (t.at? (t.cursor k))) = true at out
  simpa [skip,e] using out

theorem Valid.vacant_missing (v : t.Valid) (e : t.at? (t.cursor k) = none) : t.get k = none := by
  apply (t.missing k).mpr
  intro j value hit
  have lt := inside hit
  have nz : t.width ≠ 0 := by omega
  have near := v.depth_lt nz k
  have curr := v.cursor_lt nz k
  have dist : t.dist k (t.cursor k) = t.depth k := dist_pos near
  by_cases prior : t.dist k j < t.depth k
  · obtain ⟨x,found,diff⟩ := before prior
    rw [pos_dist lt,hit] at found
    cases found
    exact diff rfl
  by_cases same : t.dist k j = t.depth k
  · have jEq : t.cursor k = j := by rw [cursor,←same,pos_dist lt]
    rw [jEq,hit] at e
    contradiction
  · exact v.reachable j _ hit _ curr (show t.dist k (t.cursor k) < t.dist k j by omega) e

/-- The cyclic probe and a full scan of the stored pairs agree. -/
theorem Valid.terminal (v : t.Valid) (k : UInt64) :
    t.at? (t.cursor k) = (t.get k).map (Pair.mk k) := by
  cases e : t.at? (t.cursor k) with
  | none => rw [v.vacant_missing e]; rfl
  | some x =>
    obtain ⟨a,b⟩ := x
    have eq : a = k := v.cursor_key e
    subst a
    rw [stored v.unique e]
    rfl

end Table

end Vive.Core.Reference.Library.WordMap
