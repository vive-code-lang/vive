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

private theorem WordRelation.below {r : WordRelation} {k x : UInt64} (z : r.holds 0 k.toNat) (le : r.impliesLE) :
    r.holds x.toNat k.toNat ↔ x ≤ (r.upperBound k.toNat).toUInt64 := by
  have size : r.upperBound k.toNat < UInt64.size := by
    have fit := k.toNat_lt
    cases r <;> simp only [upperBound,UInt64.size] <;> omega
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' size]
  cases r <;> simp_all [holds,impliesLE,upperBound] <;> omega

abbrev Cmp.evalLiteral (cmp : Cmp) (k : UInt64) (rev : Bool) (x : UInt64) :=
  if rev then cmp.eval k x else cmp.eval x k

private abbrev Cmp.relation (cmp : Cmp) (rev ok : Bool) :=
  if rev then (cmp.edge ok).flip else cmp.edge ok

private theorem Cmp.literal_iff (cmp : Cmp) (rev ok) (x k : UInt64) :
    (cmp.relation rev ok).holds x.toNat k.toNat ↔ cmp.evalLiteral k rev x = ok := by
  cases rev
  · exact cmp.edge_iff ok x k
  · exact (WordRelation.flip_iff _).trans (cmp.edge_iff ok k x)

/-- The words up to and including `limit` select `edge`. -/
structure Cmp.Cut (cmp : Cmp) (k : UInt64) (rev : Bool) where
  limit : UInt64
  edge : Bool
  sound : ∀ x, cmp.evalLiteral k rev x = if x ≤ limit then edge else !edge

/-- Use the relation on the edge taken by zero to recover its entire interval. -/
def Cmp.cut? (cmp : Cmp) (k : UInt64) (rev : Bool) : Option (Cmp.Cut cmp k rev) :=
  let edge := cmp.evalLiteral k rev 0
  let r := cmp.relation rev edge
  if le : r.impliesLE then
    some ⟨(r.upperBound k.toNat).toUInt64,edge,fun x => by
      have z : r.holds 0 k.toNat := (cmp.literal_iff rev edge 0 k).mpr rfl
      have test := (cmp.literal_iff rev edge x k).symm.trans (WordRelation.below z le)
      split
      · exact test.mpr ‹_›
      · exact Bool.eq_not_of_ne (mt test.mp ‹_›)⟩
  else none

theorem Cmp.zeroEdge_eval {cmp : Cmp} (hit : cmp.zeroEdge? k reversed = some z) (x : UInt64) :
    (if reversed then cmp.eval k x else cmp.eval x k) = (if x == 0 then z else !z) := by
  change (if (cmp.relation reversed (cmp.evalLiteral k reversed 0)).upperBound k.toNat == 0
    then some (cmp.evalLiteral k reversed 0) else none) = some z at hit
  split at hit <;> cases hit
  rename_i bound
  change cmp.evalLiteral k reversed x = _
  split
  · rw [beq_iff_eq.mp ‹x == 0›]
  · apply Bool.eq_not_of_ne
    intro same
    have hi := WordRelation.upper_sound ((cmp.literal_iff reversed _ x k).mpr same) x.toNat_lt
    rw [beq_iff_eq.mp bound] at hi
    exact ‹¬ (x == 0)› (beq_iff_eq.mpr (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero hi)))

end Vive.Core.IR
