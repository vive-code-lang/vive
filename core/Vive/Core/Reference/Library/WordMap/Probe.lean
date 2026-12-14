-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Model

/-! The probe stops within one circuit. A vacant terminal slot proves
    absence because every resident is reachable from its home, and an
    occupied terminal slot carries the requested pair. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable [KeyForm K] {t : Table K} {k : K}

theorem pos_lt (d : j < t.width) : t.pos k j < t.width := after_lt (KeyForm.inside k (by omega)) d
theorem dist_lt (i : j < t.width) : t.dist k j < t.width := distance_lt (KeyForm.inside k (by omega)) i
theorem pos_dist (i : j < t.width) : t.pos k (t.dist k j) = j := after_distance (KeyForm.inside k (by omega)) i
theorem dist_pos (d : j < t.width) : t.dist k (t.pos k j) = j := distance_after (KeyForm.inside k (by omega)) d

theorem pos_succ (d : j+1 < t.width) : next t.width (t.pos k j) = t.pos k (j+1) :=
  after_succ (KeyForm.inside k (by omega)) d

@[simp] theorem start (t : Table K) (k : K) : t.pos k 0 = KeyForm.home t.width k := by
  by_cases nz : t.width = 0
  · simp [pos,nz,after]
  · simp [pos,after,KeyForm.inside k (show 0 < t.width by omega)]

theorem Valid.origin_fit (v : t.Valid) (k : K) : KeyForm.home t.width k < 2^64 := by
  by_cases nz : t.width = 0
  · rw [nz];exact KeyForm.empty_fit _
  · exact Nat.lt_trans (KeyForm.inside k (by omega)) v.layout.fits

variable [DecidableEq K]

theorem Valid.search (v : t.Valid) (k : K) : (t.search k).Valid := by
  refine ⟨KeyForm.inside k,fun nz => Nat.lt_of_le_of_lt v.load (v.layout.spare nz),?_,?_⟩
  · rintro i j ⟨a,b⟩ ⟨c,d⟩ h g yes other
    have e : a=k := eq_of_beq yes
    have f : c=k := eq_of_beq other
    subst a;subst c
    exact v.unique i j k b d h g
  · intro i x hit yes
    have e : x.key=k := eq_of_beq yes
    subst k
    exact v.reachable i x hit

/-- Number of nonmatching occupied buckets preceding the result. -/
def depth (t : Table K) (k : K) := (t.search k).depth
def cursor (t : Table K) (k : K) := t.pos k (t.depth k)

theorem depth_le (t : Table K) (k : K) : t.depth k ≤ t.width := (t.search k).depth_le

theorem before (h : d < t.depth k) : ∃ x, t.at? (t.pos k d) = some x ∧ x.key ≠ k := by
  obtain ⟨x,e,miss⟩ := MapProbe.Search.before (s:=t.search k) h
  exact ⟨x,e,by simpa [search] using miss⟩

theorem Valid.depth_lt (v : t.Valid) (nz : t.width ≠ 0) (k : K) : t.depth k < t.width :=
  (v.search k).depth_lt nz

theorem Valid.cursor_lt (v : t.Valid) (nz : t.width ≠ 0) (k : K) : t.cursor k < t.width :=
  (v.search k).cursor_lt nz

theorem Valid.cursor_fit (v : t.Valid) (k : K) : t.cursor k < 2^64 :=
  (v.search k).cursor_fit (v.origin_fit k) v.layout.fits

theorem Valid.cursor_key (v : t.Valid) (e : t.at? (t.cursor k) = some x) : x.key = k :=
  eq_of_beq ((v.search k).accepts e)

theorem Valid.vacant_missing (v : t.Valid) (e : t.at? (t.cursor k) = none) : t.get k = none := by
  change (t.search k).get.map Pair.value=none
  rw [(v.search k).absent e]; rfl

/-- The cyclic probe and a full scan of the stored pairs agree. -/
theorem Valid.terminal (v : t.Valid) (k : K) :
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

/-- Resolve a public query to the identity used in a physical bucket.
    A miss supplies the original key for insertion. -/
class QueryKey (K : Type) [KeyForm K] [DecidableEq K] where
  valid : Table K → Prop
  full : ∀ {t}, valid t → t.Valid
  selected : Table K → K → K
  fresh : ∀ {t}, valid t → ∀ k, t.get (selected t k)=none → selected t k=k
  work : Table K → K → Nat

instance : QueryKey UInt64 := ⟨Table.Valid,id,fun _ key => key,fun _ _ _ => rfl,Table.depth⟩

end Vive.Core.Reference.Library.WordMap
