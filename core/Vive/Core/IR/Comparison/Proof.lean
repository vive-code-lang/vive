-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

/-! Interval decisions and bounds learned from either edge of an
    unsigned comparison agree with the IR word operation. -/
namespace Vive.Core.IR

theorem Cmp.onIntervals_sound {cmp : Cmp} {alo ahi blo bhi a b : UInt64} {take : Bool}
    (al : alo ≤ a) (ah : a ≤ ahi) (bl : blo ≤ b) (bh : b ≤ bhi)
    (hit : cmp.onIntervals alo ahi blo bhi = some take) : cmp.eval a b = take := by
  cases cmp <;> simp only [Cmp.onIntervals, Cmp.eval] at *
  all_goals split at hit <;> (try split at hit) <;>
    simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] <;> try omega
  have ha : a = alo := UInt64.toNat_inj.mp (by omega)
  have hb : b = blo := UInt64.toNat_inj.mp (by omega)
  simpa [ha, hb] using hit

namespace WordRelation

theorem strict_sound {read : α → UInt64 → Prop} {r : WordRelation}
    (left : read a x) (right : read b y) (ordered : r.holds x.toNat y.toNat)
    (hit : r.strictOperands? a b = some (lo,hi)) :
    ∃ l h, read lo l ∧ read hi h ∧ l.toNat < h.toNat := by
  cases r <;> simp [strictOperands?] at hit
  · obtain ⟨rfl,rfl⟩ := hit
    exact ⟨x,y,left,right,ordered⟩
  · obtain ⟨rfl,rfl⟩ := hit
    exact ⟨y,x,right,left,ordered⟩

theorem le_of_edge {r : WordRelation} (edge : r.holds a b) (ordered : r.impliesLE = true) :
    a ≤ b := by cases r <;> simp_all [holds,impliesLE] <;> omega

theorem flip_sound {r : WordRelation} (h : r.holds a b) : r.flip.holds b a := by
  cases r <;> simp_all [holds,flip] <;> omega

theorem lower_sound {r : WordRelation} (h : r.holds a b) : r.lowerBound b ≤ a := by
  cases r <;> cases b <;> simp_all [holds,lowerBound] <;> omega

theorem upper_sound {r : WordRelation} (h : r.holds a b) (word : a < UInt64.size) :
    a ≤ r.upperBound b := by
  change a < 18446744073709551616 at word
  cases r <;> simp_all [holds,upperBound] <;> omega

end WordRelation

theorem Cmp.edge_sound (cmp : Cmp) (a b : UInt64) : (cmp.edge (cmp.eval a b)).holds a.toNat b.toNat := by
  cases taken : cmp.eval a b <;> cases cmp <;>
    simp_all [Cmp.eval,Cmp.edge,WordRelation.holds,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj] <;> omega

end Vive.Core.IR
