-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- The lanes that pass a comparison between the unit counter and a uniform
    word form a prefix of the fitted group, or the complement of one. -/
structure PrefixTest where
  bound : Arg
  inclusive : Bool
  inside : Bool
  deriving Inhabited

def PrefixTest.ofComparison (cmp : Cmp) (counterFirst takeTrue : Bool) (bound : Arg) : Option PrefixTest :=
  match cmp, counterFirst with
  | .lt, true => some ⟨bound,false,takeTrue⟩
  | .le, true => some ⟨bound,true,takeTrue⟩
  | .lt, false => some ⟨bound,true,!takeTrue⟩
  | .le, false => some ⟨bound,false,!takeTrue⟩
  | .eq, _ => none

def Test.prefix? (test : Test) (counter : Nat) (cursors : Array Nat) : Option PrefixTest := do
  let uniform : Value → Option Arg := fun
    | .literal n => some (.lit n)
    | .input i => if cursors.contains i then none else some (.reg i)
    | .term _ => none
  if test.left == .input counter then
    PrefixTest.ofComparison test.cmp true test.takeTrue (← uniform test.right)
  else if test.right == .input counter then
    PrefixTest.ofComparison test.cmp false test.takeTrue (← uniform test.left)
  else none

/-- Subtract only an ordered pair and clip before adding the inclusive endpoint. -/
def PrefixTest.count (inclusive : Bool) (first bound width : Nat) : Nat :=
  if bound < first then 0 else if width ≤ bound - first then width
  else bound - first + (if inclusive then 1 else 0)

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
  cases cmp <;> cases firstSide <;> simp [ofComparison] at made <;> subst cut <;>
    cases takeTrue <;> simp [IR.Cmp.eval,word_iff active fits,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  all_goals simp only [← decide_not, Nat.not_lt, Nat.not_le]

end Vive.Core.Loops.Lanes
