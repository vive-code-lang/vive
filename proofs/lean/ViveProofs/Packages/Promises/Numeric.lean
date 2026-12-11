-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.NumericProof
import Vive.Surface.Package.Archive.Header

/-! Numeric contracts describe the intervals on which a scheme can
    be instantiated. Two extremal domains witness the precision of
    the compatibility decision on canonical published requirements. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Surface NumericRequirements

theorem numeric_roundtrip (r : NumericRequirements) : fromJson? (toJson r) = .ok r := by
  cases r with | mk s a b => cases a <;> cases b <;> rfl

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
  if q.unsigned then ⟨0,max 0 (endBound q)⟩ else ⟨minimum,endBound q⟩

def latest (q : NumericRequirements) : NumericDomain :=
  ⟨startBound q,if startBound q < 0 then 2^63-1 else maximum⟩

variable {r old new : NumericRequirements}

private theorem feasible (h : Canonical r) :
    (if r.unsigned then 0 else minimum) ≤ startBound r ∧ endBound r ≤ maximum ∧
    (r.unsigned = false → endBound r < 2^63) := by
  have pos : (decide ((if r.unsigned then 0 else minimum) ≤ startBound r) && decide (endBound r ≤ maximum)) := h.possible
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pos
  exact ⟨pos.1,pos.2,h.normalized⟩

private theorem accepts (r : NumericRequirements) (d : NumericDomain) :
    r.accepts d ↔ (r.unsigned → 0 ≤ d.lower) ∧ d.lower ≤ startBound r ∧ endBound r ≤ d.upper := Iff.rfl

private theorem legal (d : NumericDomain) :
    Legal d ↔ d.lower ≤ d.upper ∧ minimum ≤ d.lower ∧ d.upper ≤ maximum ∧ (d.lower < 0 → d.upper < 2^63) :=
  ⟨fun h => ⟨h.ordered,h.minimum,h.maximum,h.negative⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem least_domain (h : Canonical r) : Legal (least r) ∧ r.accepts (least r) := by
  have bounds := feasible h
  have last := h.finish
  rw [legal,accepts]
  cases sign : r.unsigned <;> simp [least,minimum,maximum,sign] at * <;> omega

theorem latest_domain (h : Canonical r) : Legal (latest r) ∧ r.accepts (latest r) := by
  have bounds := feasible h
  have first := h.start
  rw [legal,accepts]
  by_cases negative : startBound r < 0 <;>
    cases sign : r.unsigned <;> simp [latest,negative,minimum,maximum,sign] at bounds first ⊢ <;> omega

def Widens (old new : NumericRequirements) := ∀ d, Legal d → old.accepts d → new.accepts d

theorem widens (h : old.implies new) : Widens old new := fun _ d => weakening d.ordered h

theorem implies_iff (h : Canonical old) : old.implies new ↔ Widens old new := by
  refine ⟨widens,fun all => ?_⟩
  have low := (accepts _ _).mp (all _ (least_domain h).1 (least_domain h).2)
  have high := ((accepts _ _).mp (all _ (latest_domain h).1 (latest_domain h).2)).2.1
  change ((!new.unsigned || old.unsigned) && decide (startBound old ≤ startBound new) &&
    decide (endBound new ≤ if old.unsigned then max 0 (endBound old) else endBound old))
  cases prior : old.unsigned <;> cases next : new.unsigned <;> simp [prior,next,latest,least,minimum] at * <;> omega

theorem trans (more : a.implies b) (again : b.implies c) : NumericRequirements.implies a c := by
  cases x : a.unsigned <;> cases y : b.unsigned <;> cases z : c.unsigned <;>
    simp [NumericRequirements.implies,x,y,z] at * <;> omega

theorem reflexive (r : NumericRequirements) : r.implies r := by
  cases sign : r.unsigned <;> simp [NumericRequirements.implies,sign] <;> omega

end ViveProofs.Packages.Contracts
