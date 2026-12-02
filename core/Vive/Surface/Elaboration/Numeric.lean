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

/-- Numeric domains use one full signed or unsigned 64-bit carrier. -/
structure Legal (d : NumericDomain) : Prop where
  ordered : d.lower ≤ d.upper
  minimum : low ≤ d.lower
  maximum : d.upper ≤ high
  negative : d.lower < 0 → d.upper < 2^63

theorem empty_accepts (ok : Legal d) : ({} : NumericRequirements).accepts d :=
  ⟨(fun h => nomatch h),Int.le_trans ok.ordered ok.maximum,Int.le_trans ok.minimum ok.ordered⟩

theorem signed_iff (r : NumericRequirements) (d : NumericDomain) :
    r.signed.accepts d ↔ r.accepts d ∧ d.lower < 0 := by
  cases h : r.unsigned <;> simp [signed,lower,accepts,Int.le_min,h] <;> omega

theorem zeroBased_iff (r : NumericRequirements) (d : NumericDomain) :
    r.zeroBased.accepts d ↔ r.accepts d ∧ d.lower = 0 := by
  cases h : r.unsigned <;> simp [zeroBased,lower,accepts,Int.le_min,h] <;> omega

/-- Literals in operands need only fit the carrier chosen by signedness. -/
def fitsCarrier (d : NumericDomain) (n : Int) :=
  if d.lower < 0 then low ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n ≤ high

theorem carrier_iff (r : NumericRequirements) (n : Int) (lo : low ≤ n) (hi : n ≤ high) :
    (r.carrier n).accepts d ↔ r.accepts d ∧ fitsCarrier d n := by
  cases h : r.unsigned <;>
    simp [carrier,signed,lower,accepts,fitsCarrier,h] <;>
    split <;> split <;> (try split) <;> simp [h,Int.le_min] <;> omega

theorem containing_iff (r : NumericRequirements) (n : Int) (ok : Legal d) :
    (r.containing n).accepts d ↔ r.accepts d ∧ d.lower ≤ n ∧ n ≤ d.upper := by
  rcases ok with ⟨ordered,minimum,maximum,negative⟩
  cases h : r.unsigned <;>
    simp [containing,carrier,signed,lower,accepts,Int.le_min,Int.max_le,h] <;>
    split <;> (try split) <;> simp [h,Int.le_min] <;> omega

theorem fullWord_iff (r : NumericRequirements) (ok : Legal d) :
    r.fullWord.accepts d ↔ r.accepts d ∧ d.lower = 0 ∧ d.upper = 2^64-1 := by
  rw [fullWord, containing_iff _ _ ok,zeroBased_iff]
  have hi := ok.maximum
  unfold high at *
  constructor <;> rintro h
  · exact ⟨h.1.1,h.1.2,Int.le_antisymm hi h.2.2⟩
  · refine ⟨⟨h.1,h.2.1⟩,?_,?_⟩ <;> omega

/-- Demanding an upper endpoint beyond Int64.max already selects unsigned
    transport. All compiler updates preserve this implication. -/
def Normalized (r : NumericRequirements) := r.unsigned = false → r.upperAtLeast.getD low < 2^63

theorem normalized_empty : Normalized {} := by simp [Normalized,low]

theorem Normalized.signed {r : NumericRequirements} (ok : r.Normalized) : r.signed.Normalized := ok
theorem normalized_zeroBased (r : NumericRequirements) : r.zeroBased.Normalized := by
  simp [Normalized,zeroBased]
theorem Normalized.carrier {r : NumericRequirements} (ok : r.Normalized) (n : Int) : (r.carrier n).Normalized := by
  unfold NumericRequirements.carrier
  split
  · exact ok.signed
  · split
    · simp [Normalized]
    · exact ok

theorem Normalized.containing {r : NumericRequirements} (ok : r.Normalized) (n : Int) : (r.containing n).Normalized := by
  unfold NumericRequirements.containing NumericRequirements.carrier
  split
  · simp only [Normalized, NumericRequirements.signed, lower, Option.getD_some] at *
    intro h; have bound := ok h; omega
  · split
    · simp [Normalized,lower]
    · simp only [Normalized,lower, Option.getD_some] at *
      intro h; have bound := ok h; omega

theorem normalized_fullWord (r : NumericRequirements) : r.fullWord.Normalized :=
  (normalized_zeroBased r).containing _

/-- Exact emptiness test. Full carrier intervals serve as logical witnesses
    only. The compiler never instantiates a scheme with one to check its body. -/
theorem possible_iff {r : NumericRequirements} (ok : r.Normalized) : r.possible ↔ ∃ d, Legal d ∧ r.accepts d := by
  constructor
  · intro yes
    cases h : r.unsigned
    · have bound := ok h
      refine ⟨⟨low,2^63-1⟩,⟨?_,?_,?_,?_⟩,?_⟩ <;>
        simp [accepts,possible,h,low,high] at * <;> omega
    · refine ⟨⟨0,high⟩,⟨?_,?_,?_,?_⟩,?_⟩ <;>
        simp [accepts,possible,h,low,high] at * <;> omega
  · rintro ⟨d,legal,sat⟩
    obtain ⟨order,lo,hi,_⟩ := legal
    cases h : r.unsigned <;> simp [possible,accepts,h] at * <;> omega

end NumericRequirements
end Vive.Surface
