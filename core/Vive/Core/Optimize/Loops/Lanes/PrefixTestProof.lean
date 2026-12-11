-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
import Vive.Core.Optimize.Loops.Lanes.Prefix

namespace Vive.Core.Loops.Lanes

theorem PrefixTest.count_iff {first bound width lane : Nat} (active : lane < width) (inclusive : Bool) :
    lane < count inclusive first bound width ↔ if inclusive then first + lane ≤ bound else first + lane < bound := by
  cases inclusive <;> simp only [count, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  all_goals split <;> try omega
  all_goals split <;> omega

theorem PrefixTest.word_iff {first bound : UInt64} {width lane : Nat} (active : lane < width)
    (fits : first.toNat + width ≤ UInt64.size) (inclusive : Bool) :
    lane < count inclusive first.toNat bound.toNat width ↔
      if inclusive then first + lane.toUInt64 ≤ bound else first + lane.toUInt64 < bound := by
  change first.toNat + width ≤ 2^64 at fits
  have inside : lane < 2^64 := by omega
  have sum : (first + lane.toUInt64).toNat = first.toNat + lane := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt inside]
    exact Nat.mod_eq_of_lt (by omega)
  rw [count_iff active]
  cases inclusive <;> simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, sum]

theorem PrefixTest.comparison {cmp firstSide takeTrue limitArg cut}
    (made : ofComparison cmp firstSide takeTrue limitArg = some cut)
    {first bound : UInt64} {width lane : Nat} (active : lane < width)
    (fits : first.toNat + width ≤ UInt64.size) :
    (decide (lane < count cut.inclusive first.toNat bound.toNat width) == cut.inside) =
      (cmp.eval (if firstSide then first + lane.toUInt64 else bound)
        (if firstSide then bound else first + lane.toUInt64) == takeTrue) := by
  have edge (x y : UInt64) :
      (if firstSide then cmp.edge takeTrue else (cmp.edge takeTrue).flip).holds x.toNat y.toNat ↔
        cmp.eval (if firstSide then x else y) (if firstSide then y else x) = takeTrue := by
    cases firstSide <;> simp [IR.WordRelation.flip_iff, IR.Cmp.edge_iff]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← edge]
  dsimp only [ofComparison] at made
  generalize (if firstSide then cmp.edge takeTrue else (cmp.edge takeTrue).flip) = r at made ⊢
  cases r <;> simp at made <;> subst cut <;>
    simp [IR.WordRelation.holds, word_iff active fits, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

end Vive.Core.Loops.Lanes
