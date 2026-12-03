-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Traversal

/-! A legal candidate interval survives the whole constant pass
    precisely when each lexical requirement holds. The rule has
    no mutable state and the sites supply only types and calls. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (Legal fitsCarrier)
open ViveProofs.Parser (Reads finish_iff)

private theorem read (c : Constants) (xs : Array Stmt) (out : Constants) :
    constants c xs = .ok out ↔ Reads (Constants.foldBlock xs) c () out := by
  unfold constants
  constructor
  · intro h
    obtain ⟨⟨_,z⟩,ok,eq⟩ := Vive.Core.Result.bind_ok h
    cases eq
    exact finish_iff.mp ok
  · intro h
    rw [finish_iff.mpr h]
    rfl

theorem constants_iff (c : Constants) (xs : Array Stmt) (legal : Legal d) :
    (∃ out, constants c xs = .ok out ∧ out.needs.accepts d) ↔
      c.needs.accepts d ∧ (body (view c) xs).accepts d := by
  rw [← (compute_body (view c) xs).accepts legal]
  simp only [read]
  constructor
  · rintro ⟨z,h⟩; exact ⟨(),z,h⟩
  · rintro ⟨_,z,h⟩; exact ⟨z,h⟩

theorem constants_out (ok : constants c xs = .ok out) : Success c (body (view c) xs) () out :=
  (compute_body (view c) xs).success ((read ..).mp ok)

theorem stored_iff {g : View} {e : Expr} (typed : g.typeAt e.site.key = some ty) (rigid : g.binder = some ty)
    (n : Int) (force : Bool) (d : NumericDomain) :
    (store g e (some n) force).accepts d ↔
      ((force = true ∨ e.site.key ∈ g.stored) → d.lower ≤ n ∧ n ≤ d.upper) := by
  simp [store,InRange,typed,View.domain,rigid]

theorem literal_iff {g : View} {e : Expr} (typed : g.typeAt e.site.key = some ty) (rigid : g.binder = some ty)
    (fresh : g.types.domain ty = none) (number : ty ≠ .named "Bool") (n : Int) (d : NumericDomain) :
    (literal g e n).accepts d ↔ fitsCarrier d n ∧ (e.site.key ∈ g.stored → d.lower ≤ n ∧ n ≤ d.upper) := by
  simp only [literal,typed,bind_accepts,Condition.test,rigid_permit rigid fresh number,stored_iff typed rigid]
  simp

/-- The stored literal itself witnesses that the carrier holds its
    value when it lies inside a legal interval. -/
theorem stored_literal {g : View} {e : Expr} (typed : g.typeAt e.site.key = some ty) (rigid : g.binder = some ty)
    (fresh : g.types.domain ty = none) (number : ty ≠ .named "Bool") (stored : e.site.key ∈ g.stored)
    (n : Int) (legal : Legal d) :
    (literal g e n).accepts d ↔ d.lower ≤ n ∧ n ≤ d.upper := by
  rw [literal_iff typed rigid fresh number]
  simp only [stored,true_implies]
  apply and_iff_right_of_imp
  intro h
  rcases legal with ⟨_,lo,hi,neg⟩
  change -(2^63) ≤ d.lower at lo
  change d.upper ≤ 2^64-1 at hi
  change if d.lower < 0 then -(2^63) ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n ≤ 2^64-1
  split <;> omega

end ViveProofs.Inference.Package.Intervals.Folding

namespace ViveProofs.Inference.Package.Intervals
open Vive.Surface.Elaboration

theorem folded_bounds (ok : constants c body = .ok d) (h : Bounds c.needs) : Bounds d.needs :=
  (Folding.constants_out ok).bounds h

end ViveProofs.Inference.Package.Intervals
