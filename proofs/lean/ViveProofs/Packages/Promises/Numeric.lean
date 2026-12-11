-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.NumericProof
import Vive.Surface.Package.Archive.Header

/-! Numeric contracts describe the intervals on which a scheme can
    be instantiated. Declared intervals have two extremal witnesses.
    Fixed-width promises cover a finite set of built-in representations. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Surface NumericRequirements

theorem numeric_roundtrip (r : NumericRequirements) : fromJson? (toJson r) = .ok r := by
  cases r with | mk s a b w => cases a <;> cases b <;> cases w <;> rfl

def minimum : Int := -(2^63)
def maximum : Int := 2^64-1
def startBound (q : NumericRequirements) := q.lowerAtMost.getD maximum
def endBound (q : NumericRequirements) := q.upperAtLeast.getD minimum

structure Canonical (q : NumericRequirements) : Prop where
  possible : q.possible
  normalized : q.Normalized
  start : startBound q ≤ maximum
  finish : minimum ≤ endBound q

def least (q : NumericRequirements) : NumericDomain :=
  if q.unsigned then .interval 0 (max 0 (endBound q)) else .interval minimum (endBound q)

def latest (q : NumericRequirements) : NumericDomain :=
  .interval (startBound q) (if startBound q < 0 then 2^63-1 else maximum)

variable {r old new : NumericRequirements}

private theorem feasible (h : Canonical r) :
    (if r.unsigned then 0 else minimum) ≤ startBound r ∧ endBound r ≤ maximum ∧
    (r.unsigned = false → endBound r < 2^63) := by
  have pos : (decide ((if r.unsigned then 0 else minimum) ≤ startBound r) && decide (endBound r ≤ maximum)) := h.possible
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pos
  exact ⟨pos.1,pos.2,h.normalized⟩

private theorem accepts (r : NumericRequirements) (d : NumericDomain) :
    r.accepts d ↔ (r.unsigned → 0 ≤ d.lower) ∧ d.lower ≤ startBound r ∧ endBound r ≤ d.upper ∧
      permitsWidth d r.fixedWidth? := Iff.rfl

private theorem legal (d : NumericDomain) :
    Legal d ↔ d.lower ≤ d.upper ∧ minimum ≤ d.lower ∧ d.upper ≤ maximum ∧ (d.lower < 0 → d.upper < 2^63) :=
  ⟨fun h => ⟨h.ordered,h.minimum,h.maximum,h.negative⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem least_domain (h : Canonical r) (free : r.fixedWidth? ≠ some true) :
    Legal (least r) ∧ r.accepts (least r) := by
  have bounds := feasible h
  have last := h.finish
  rw [legal,accepts]
  cases sign : r.unsigned <;>
    simp [least,minimum,maximum,NumericDomain.lower,NumericDomain.upper,permitsWidth,sign,free] at bounds last ⊢ <;> omega

theorem latest_domain (h : Canonical r) (free : r.fixedWidth? ≠ some true) :
    Legal (latest r) ∧ r.accepts (latest r) := by
  have bounds := feasible h
  have first := h.start
  rw [legal,accepts]
  by_cases negative : startBound r < 0 <;>
    cases sign : r.unsigned <;>
      simp [latest,negative,minimum,maximum,NumericDomain.lower,NumericDomain.upper,permitsWidth,sign,free] at bounds first ⊢ <;> omega

def Widens (old new : NumericRequirements) := ∀ d, Legal d → old.accepts d → new.accepts d

theorem widens (h : old.implies new) : Widens old new := fun _ d => weakening d h

theorem implies_iff (h : Canonical old) : old.implies new ↔ Widens old new := by
  refine ⟨widens,fun all => ?_⟩
  by_cases fixed : old.fixedWidth? = some true
  · exact (fixed_implies fixed).mpr (fun rep => all _ (legal_integer rep))
  simp only [implies,if_neg fixed]
  have low := (accepts _ _).mp (all _ (least_domain h fixed).1 (least_domain h fixed).2)
  have high := (accepts _ _).mp (all _ (latest_domain h fixed).1 (latest_domain h fixed).2)
  by_cases needs : new.fixedWidth? = some true
  · simp only [if_pos needs,Bool.and_eq_true]
    have a := low.2.2.2 needs
    have b := high.2.2.2 needs
    change (old.unsigned && decide (startBound old ≤ 0) && decide (maximum ≤ endBound old)) = true ∧
      ((!new.unsigned || decide (0 ≤ 0)) && decide (0 ≤ startBound new) && decide (endBound new ≤ maximum)) = true
    cases prior : old.unsigned <;>
      simp [prior,latest,least,minimum,maximum,NumericDomain.lower,NumericDomain.upper,NumericDomain.allowsWrapping] at low a b ⊢ <;> omega
  simp only [if_neg needs]
  change ((!new.unsigned || old.unsigned) && decide (startBound old ≤ startBound new) &&
    decide (endBound new ≤ if old.unsigned then max 0 (endBound old) else endBound old))
  cases prior : old.unsigned <;> cases next : new.unsigned <;>
    simp [prior,next,latest,least,minimum,NumericDomain.lower,NumericDomain.upper] at high low ⊢ <;> omega

theorem trans (more : a.implies b) (again : b.implies c) : NumericRequirements.implies a c := by
  by_cases fixed : a.fixedWidth? = some true
  · exact (fixed_implies fixed).mpr fun rep h =>
      weakening (legal_integer rep) again (weakening (legal_integer rep) more h)
  simp only [implies,if_neg fixed] at more ⊢
  by_cases middle : b.fixedWidth? = some true
  · simp only [if_pos middle,Bool.and_eq_true,permitsRep_iff] at more
    have word := (permitsRep_iff _ _).mpr (weakening (legal_integer _) again more.2)
    split
    · simp [more.1,word]
    · have pins := more.1
      simp only [pinsWord,Bool.and_eq_true,decide_eq_true_eq] at pins
      simp [includesIntervals,permitsRep,pins.1.1,Vive.Core.IntRep.lower,Vive.Core.IntRep.upper,
        Vive.Core.IntRep.bits,Vive.Core.IR.WordWidth.bits,maxUnsigned] at pins word ⊢
      omega
  simp only [if_neg middle] at more
  simp only [implies,if_neg middle] at again
  by_cases last : c.fixedWidth? = some true
  · simp only [if_pos last,Bool.and_eq_true] at again ⊢
    refine ⟨?_,again.2⟩
    have pin := again.1
    cases x : a.unsigned <;> cases y : b.unsigned <;>
      simp [includesIntervals,pinsWord,x,y,maxUnsigned] at pin more ⊢ <;> omega
  simp only [if_neg last] at again ⊢
  cases x : a.unsigned <;> cases y : b.unsigned <;> cases z : c.unsigned <;>
    simp [includesIntervals,x,y,z] at more again ⊢ <;> omega

theorem reflexive (r : NumericRequirements) : r.implies r := by
  by_cases fixed : r.fixedWidth? = some true
  · exact (fixed_implies fixed).mpr fun _ h => h
  cases sign : r.unsigned <;> simp [implies,fixed,includesIntervals,sign] <;> omega

end ViveProofs.Packages.Contracts
