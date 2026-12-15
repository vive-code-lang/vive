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

theorem flip_iff (r : WordRelation) : r.flip.holds b a ↔ r.holds a b := by
  cases r <;> simp [holds,flip] <;> omega

theorem flip_sound {r : WordRelation} (h : r.holds a b) : r.flip.holds b a :=
  (flip_iff r).mpr h

theorem lower_sound {r : WordRelation} (h : r.holds a b) : r.lowerBound b ≤ a := by
  cases r <;> cases b <;> simp_all [holds,lowerBound] <;> omega

theorem upper_sound {r : WordRelation} (h : r.holds a b) (word : a < UInt64.size) :
    a ≤ r.upperBound b := by
  change a < 18446744073709551616 at word
  cases r <;> simp_all [holds,upperBound] <;> omega

end WordRelation

/-- The relation holds exactly when the operands select this edge. -/
theorem Cmp.edge_iff (cmp : Cmp) (ok : Bool) (a b : UInt64) :
    (cmp.edge ok).holds a.toNat b.toNat ↔ cmp.eval a b = ok := by
  cases cmp <;> cases ok <;>
    simp [Cmp.eval, Cmp.edge, WordRelation.holds, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj]

theorem Cmp.edge_sound (cmp : Cmp) (a b : UInt64) : (cmp.edge (cmp.eval a b)).holds a.toNat b.toNat :=
  (cmp.edge_iff _ a b).mpr rfl

theorem Cmp.zeroEdge_eval {cmp : Cmp} (hit : cmp.zeroEdge? k reversed = some z) (x : UInt64) :
    (if reversed then cmp.eval k x else cmp.eval x k) = (if x == 0 then z else !z) := by
  have holds : (if reversed then (cmp.edge (cmp.eval k x)).flip else cmp.edge (cmp.eval x k)).holds
      x.toNat k.toNat := by
    cases reversed
    · exact cmp.edge_sound x k
    · exact WordRelation.flip_sound (cmp.edge_sound k x)
  have upper := WordRelation.upper_sound holds x.toNat_lt
  cases reversed <;> simp only [Cmp.zeroEdge?,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at *
  all_goals
    split at hit <;> cases hit
    rename_i bound
    split
    · subst x; rfl
    · rename_i nz
      apply Bool.eq_not_of_ne
      intro same
      rw [same,bound] at upper
      exact nz (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero upper))

end Vive.Core.IR
