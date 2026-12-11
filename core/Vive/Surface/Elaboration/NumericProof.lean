-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Numeric

namespace Vive.Surface
namespace NumericRequirements

def permitsWidth (d : NumericDomain) (fixed : Option Bool) : Prop := fixed = some true → d.allowsWrapping

def accepts (r : NumericRequirements) (d : NumericDomain) : Prop :=
  (r.unsigned = true → 0 ≤ d.lower) ∧ d.lower ≤ r.lowerAtMost.getD maxUnsigned ∧
  r.upperAtLeast.getD minSigned ≤ d.upper ∧ permitsWidth d r.fixedWidth?

/-- Numeric domains use one full signed or unsigned 64-bit carrier. -/
structure Legal (d : NumericDomain) : Prop where
  ordered : d.lower ≤ d.upper
  minimum : minSigned ≤ d.lower
  maximum : d.upper ≤ maxUnsigned
  negative : d.lower < 0 → d.upper < 2^63

theorem legal_integer (rep : Core.IntRep) : Legal (.integer rep) := by
  rcases rep with ⟨s,w⟩
  cases s <;> cases w <;> constructor <;> decide

private theorem integer_mem (rep : Core.IntRep) : rep ∈ integerReps := by
  rcases rep with ⟨s,w⟩
  cases s <;> cases w <;> decide

theorem permitsRep_iff (r : NumericRequirements) (rep : Core.IntRep) :
    r.permitsRep rep ↔ r.accepts (.integer rep) := by
  cases sign : r.unsigned <;>
    simp [permitsRep,accepts,permitsWidth,NumericDomain.lower,NumericDomain.upper,NumericDomain.allowsWrapping,sign,and_assoc]

theorem fixed_implies {old new : NumericRequirements} (fixed : old.fixedWidth? = some true) :
    old.implies new ↔ ∀ rep, old.accepts (.integer rep) → new.accepts (.integer rep) := by
  simp only [implies,if_pos fixed,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,← permitsRep_iff]
  constructor
  · intro h rep yes
    exact (h rep (integer_mem rep)).resolve_left (by simp [yes])
  · intro h rep _
    cases ok : old.permitsRep rep
    · exact Or.inl rfl
    · exact Or.inr (h rep ok)

private theorem word_iff (r : NumericRequirements) :
    r.accepts (.interval 0 maxUnsigned) ↔ r.accepts (.integer ⟨false,.u64⟩) := by
  rfl

theorem weakening {old new : NumericRequirements} {d : NumericDomain}
    (legal : Legal d) (compatible : old.implies new)
    (allowed : old.accepts d) : new.accepts d := by
  by_cases fixed : old.fixedWidth? = some true
  · have all := (fixed_implies fixed).mp compatible
    cases d with
    | integer rep => exact all rep allowed
    | interval lo hi =>
      have full := allowed.2.2.2 fixed
      simp only [NumericDomain.allowsWrapping,Bool.and_eq_true,beq_iff_eq] at full
      rcases full with ⟨rfl,rfl⟩
      exact (word_iff new).mpr (all _ ((word_iff old).mp allowed))
  simp only [implies,if_neg fixed] at compatible
  rcases allowed with ⟨positive,left,right,_⟩
  by_cases need : new.fixedWidth? = some true
  · simp only [if_pos need,pinsWord,Bool.and_eq_true,decide_eq_true_eq,permitsRep_iff] at compatible
    rcases compatible with ⟨⟨⟨sg,lo⟩,hi⟩,word⟩
    have first := positive sg
    have last := legal.maximum
    have a : d.lower = 0 := by omega
    have b : d.upper = maxUnsigned := by omega
    have width : d.allowsWrapping := by
      cases d <;> simp_all [NumericDomain.allowsWrapping,NumericDomain.lower,NumericDomain.upper,maxUnsigned]
    rw [accepts,a,b]
    exact ⟨fun _ => Int.le_refl _,word.2.1,word.2.2.1,fun _ => width⟩
  simp only [if_neg need,includesIntervals,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true,decide_eq_true_eq] at compatible
  rcases compatible with ⟨⟨sign,lo⟩,hi⟩
  refine ⟨fun h => ?_,Int.le_trans left lo,Int.le_trans hi ?_,fun h => (need h).elim⟩
  · exact positive (sign.resolve_left (by simp [h]))
  · split
    · rename_i yes
      exact Int.max_le.mpr ⟨Int.le_trans (positive yes) legal.ordered,right⟩
    · exact right

theorem empty_accepts (ok : Legal d) : ({} : NumericRequirements).accepts d :=
  ⟨(fun h => nomatch h),Int.le_trans ok.ordered ok.maximum,Int.le_trans ok.minimum ok.ordered,fun h => nomatch h⟩

theorem wrapping_iff (r : NumericRequirements) (d : NumericDomain) :
    r.wrapping.accepts d ↔ r.accepts d ∧ d.allowsWrapping := by
  simp only [accepts,wrapping,permitsWidth,true_implies]
  constructor
  · rintro ⟨sign,lo,hi,width⟩
    exact ⟨⟨sign,lo,hi,fun _ => width⟩,width⟩
  · rintro ⟨⟨sign,lo,hi,_⟩,width⟩
    exact ⟨sign,lo,hi,width⟩

theorem signed_iff (r : NumericRequirements) (d : NumericDomain) :
    r.signed.accepts d ↔ r.accepts d ∧ d.lower < 0 := by
  by_cases sf : permitsWidth d r.fixedWidth? <;> cases h : r.unsigned <;>
    simp [signed,requireLowerAtMost,accepts,sf,Int.le_min,h] <;> omega

theorem zeroBased_iff (r : NumericRequirements) (d : NumericDomain) :
    r.zeroBased.accepts d ↔ r.accepts d ∧ d.lower = 0 := by
  by_cases sf : permitsWidth d r.fixedWidth? <;> cases h : r.unsigned <;>
    simp [zeroBased,requireLowerAtMost,accepts,sf,Int.le_min,h] <;> omega

/-- Literals in operands need only fit the carrier chosen by signedness. -/
def fitsCarrier (d : NumericDomain) (n : Int) :=
  if d.lower < 0 then minSigned ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n ≤ maxUnsigned

theorem carrier_iff (r : NumericRequirements) (n : Int) (lo : minSigned ≤ n) (hi : n ≤ maxUnsigned) :
    (r.carrier n).accepts d ↔ r.accepts d ∧ fitsCarrier d n := by
  by_cases sf : permitsWidth d r.fixedWidth? <;> cases h : r.unsigned <;>
    simp [carrier,signed,requireLowerAtMost,accepts,sf,fitsCarrier,h] <;>
    split <;> (try split) <;> (try split) <;> simp [h,sf,Int.le_min] <;> omega

theorem containing_iff (r : NumericRequirements) (n : Int) (ok : Legal d) :
    (r.containing n).accepts d ↔ r.accepts d ∧ d.lower ≤ n ∧ n ≤ d.upper := by
  rcases ok with ⟨ordered,minimum,maximum,negative⟩
  by_cases sf : permitsWidth d r.fixedWidth? <;> cases h : r.unsigned <;>
    simp [containing,carrier,signed,requireLowerAtMost,accepts,sf,Int.le_min,Int.max_le,h] <;>
    split <;> (try split) <;> simp [h,sf,Int.le_min] <;> omega

theorem fullWord_iff (r : NumericRequirements) (ok : Legal d) :
    r.fullWord.accepts d ↔ r.accepts d ∧ d.lower = 0 ∧ d.upper = 2^64-1 := by
  rw [fullWord, containing_iff _ _ ok,zeroBased_iff]
  have hi := ok.maximum
  unfold maxUnsigned at *
  constructor <;> rintro h
  · exact ⟨h.1.1,h.1.2,Int.le_antisymm hi h.2.2⟩
  · refine ⟨⟨h.1,h.2.1⟩,?_,?_⟩ <;> omega

/-- Demanding an upper endpoint beyond Int64.max already selects unsigned
    transport. All compiler updates preserve this implication. -/
def Normalized (r : NumericRequirements) := r.unsigned = false → r.upperAtLeast.getD minSigned < 2^63

theorem normalized_empty : Normalized {} := by simp [Normalized,minSigned]

theorem Normalized.signed {r : NumericRequirements} (ok : r.Normalized) : r.signed.Normalized := ok
theorem Normalized.wrapping {r : NumericRequirements} (ok : r.Normalized) : r.wrapping.Normalized := ok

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
  · simp only [Normalized, NumericRequirements.signed,requireLowerAtMost, Option.getD_some] at *
    intro h; have bound := ok h; omega
  · split
    · simp [Normalized,requireLowerAtMost]
    · simp only [Normalized,requireLowerAtMost, Option.getD_some] at *
      intro h; have bound := ok h; omega

theorem normalized_fullWord (r : NumericRequirements) : r.fullWord.Normalized :=
  (normalized_zeroBased r).containing _

/-- Exact emptiness test. Full carrier intervals serve as logical witnesses
    only. The compiler never instantiates a scheme with one to check its body. -/
theorem possible_iff {r : NumericRequirements} (ok : r.Normalized) : r.possible ↔ ∃ d, Legal d ∧ r.accepts d := by
  constructor
  · intro yes
    refine ⟨.integer ⟨!r.unsigned,.u64⟩,legal_integer _,(permitsRep_iff _ _).mp ?_⟩
    cases h : r.unsigned <;>
      simp [possible,Normalized,permitsRep,h,minSigned,maxUnsigned,Core.IntRep.lower,Core.IntRep.upper,
        Core.IntRep.bits,Core.IR.WordWidth.bits] at yes ok ⊢ <;> omega
  · rintro ⟨d,legal,sat⟩
    obtain ⟨order,lo,hi,_⟩ := legal
    cases h : r.unsigned <;> simp [possible,accepts,h] at * <;> omega

end NumericRequirements
end Vive.Surface
