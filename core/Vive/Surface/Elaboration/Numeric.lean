-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface

/-- Conditions on the chosen domain [lower, upper]. There is no default
    domain. A negative lower bound selects signed 64-bit transport. -/
structure NumericRequirements where
  unsigned : Bool := false
  lowerAtMost : Option Int := none
  upperAtLeast : Option Int := none
  deriving Inhabited, Repr

namespace NumericRequirements

private def low : Int := -(2^63)
private def high : Int := 2^64-1

private def lower (r : NumericRequirements) (n : Int) :=
  {r with lowerAtMost := some (min n (r.lowerAtMost.getD high))}

def signed (r : NumericRequirements) := r.lower (-1)

/-- An operand literal need only fit the carrier. A stored or folded
    constant must also lie inside the declared nominal interval. -/
def carrier (r : NumericRequirements) (n : Int) :=
  if n < 0 then r.signed else if n >= 2^63 then {r with unsigned := true} else r

def containing (r : NumericRequirements) (n : Int) : NumericRequirements :=
  {(r.carrier n).lower n with upperAtLeast := some (max n (r.upperAtLeast.getD low))}

def zeroBased (r : NumericRequirements) := {r.lower 0 with unsigned := true}
def fullWord (r : NumericRequirements) := r.zeroBased.containing high

def possible (r : NumericRequirements) : Bool :=
  r.lowerAtMost.getD high >= (if r.unsigned then 0 else low) && r.upperAtLeast.getD low <= high

/-- Every domain meeting the published requirements also meets the new ones.
    A valid unsigned domain already has upper >= lower >= 0. -/
def implies (old new : NumericRequirements) : Bool :=
  let least := old.upperAtLeast.getD low
  (!new.unsigned || old.unsigned) &&
    old.lowerAtMost.getD high <= new.lowerAtMost.getD high &&
    (if old.unsigned then max 0 least else least) >= new.upperAtLeast.getD low

def accepts (r : NumericRequirements) (d : NumericDomain) : Prop :=
  (r.unsigned = true → 0 ≤ d.lower) ∧ d.lower ≤ r.lowerAtMost.getD high ∧ r.upperAtLeast.getD low ≤ d.upper

theorem weakening {old new : NumericRequirements} {d : NumericDomain}
    (interval : d.lower ≤ d.upper) (compatible : old.implies new)
    (allowed : old.accepts d) : new.accepts d := by
  simp only [implies, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq] at compatible
  rcases compatible with ⟨⟨sign, lo⟩, hi⟩
  rcases allowed with ⟨positive, left, right⟩
  refine ⟨fun h => ?_, Int.le_trans left lo, Int.le_trans hi ?_⟩
  · cases sign with
    | inl no => rw [h] at no; contradiction
    | inr yes => exact positive yes
  · split
    · rename_i yes
      exact Int.max_le.mpr ⟨Int.le_trans (positive yes) interval, right⟩
    · exact right

end NumericRequirements
end Vive.Surface
