-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Numeric
import Vive.Surface.Elaboration.Inference

/-! The upper and lower constraints accumulated while checking a
    symbolic domain stay within their respective default bounds.
    They imply canonicality once a witness interval exists. -/

namespace ViveProofs.Inference.Package.Intervals

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements
open Packages.Contracts (Canonical startBound endBound minimum maximum)

structure Bounds (r : NumericRequirements) : Prop where
  normalized : r.Normalized
  start : startBound r ≤ maximum
  finish : minimum ≤ endBound r

theorem Bounds.canonical (h : Bounds r) (possible : r.possible) : Canonical r :=
  ⟨possible,h.normalized,h.start,h.finish⟩

theorem empty : Bounds {} := ⟨normalized_empty, Int.le_refl _, Int.le_refl _⟩

theorem Bounds.signed (h : Bounds r) : Bounds r.signed := by
  refine ⟨h.normalized.signed,?_,h.finish⟩
  change min (-1) (startBound r) ≤ maximum
  have := h.start
  omega

theorem Bounds.zeroBased (h : Bounds r) : Bounds r.zeroBased := by
  refine ⟨normalized_zeroBased _,?_,h.finish⟩
  change min 0 (startBound r) ≤ maximum
  have := h.start
  omega

theorem Bounds.carrier (h : Bounds r) (n : Int) : Bounds (r.carrier n) := by
  unfold NumericRequirements.carrier
  split
  · exact h.signed
  split
  · exact ⟨(fun no => by cases no), h.start, h.finish⟩
  · exact h

theorem Bounds.containing (h : Bounds r) (n : Int) : Bounds (r.containing n) := by
  refine ⟨h.normalized.containing n,?_,?_⟩
  · change min n (startBound (r.carrier n)) ≤ maximum
    have := (h.carrier n).start
    omega
  · change minimum ≤ max n (endBound r)
    have := h.finish
    omega

theorem Bounds.wrapping (h : Bounds r) : Bounds r.wrapping := ⟨h.normalized.wrapping,h.start,h.finish⟩

theorem Bounds.fullWord (h : Bounds r) : Bounds r.fullWord := h.zeroBased.containing maximum

theorem Bounds.check {use : Constraint} (h : Bounds r) (ok : use.checkType env binder r ty = .ok post) :
    Bounds post := by
  cases use <;> simp only [Constraint.checkType] at ok <;>
    split at ok <;> (try split at ok) <;> cases ok <;>
    first | exact h | exact h.signed | exact h.zeroBased | exact h.wrapping | exact h.fullWord

end ViveProofs.Inference.Package.Intervals
