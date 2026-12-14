-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership.Decide
import Vive.Core.ByteRanges.View
import Vive.Memory.Check

/-! Public C byte views and word result pointers on a flat 64-bit target.
    Each view occupies its declared byte interval. Each pointer result
    occupies eight writable bytes. Distinct read-only inputs may overlap.
    The wrapper can use direct tests or cache the inclusive endpoints
    of a range. Positions identify arguments even when addresses agree. -/

namespace Vive.C.Views
open Core.ByteRanges

structure Addresses where
  base : Nat → UInt64
  size : Nat → UInt64
  result : Nat → UInt64

inductive Region where
  | view (position : Nat) (edit : Bool)
  | result (position : Nat)
  deriving DecidableEq, Hashable, Repr

def Region.writable : Region → Bool
  | .view _ w => w
  | .result _ => true

def Region.range (a : Addresses) : Region → Core.ByteRanges.View
  | .view i w => ⟨a.base i,a.size i,if w then .write else .read⟩
  | .result i => resultAt (a.result i)

def Region.apart (a : Addresses) (v w : Region) :=
  (v.range a).loan.span.disjoint (w.range a).loan.span

/-- Mathematical host preflight, independently of the tests the
    renderer chose. Empty views accept a null pointer. Nonempty views
    require nonzero bases and representable final byte addresses. -/
structure Admitted (a : Addresses) (regions : List Region) : Prop where
  fits : ∀ v ∈ regions, (v.range a).fits
  separate : ∀ v ∈ regions, ∀ w ∈ regions, v ≠ w → v.writable → Region.apart a v w

inductive Check where
  | valid (v : Region)
  | apart (v w : Region)
  deriving DecidableEq, Hashable, Repr

structure Test where
  check : Check
  cached : Bool := false
  deriving DecidableEq, Repr

/-- The two direct helpers and the two operations on cached ranges.
    The inputs for a cached pair refer to its earlier successful opens. -/
structure Helpers where
  valid : Core.ByteRanges.View → Bool
  overlap : Core.ByteRanges.View → Core.ByteRanges.View → Bool
  open_ : Core.ByteRanges.View → Bool
  cached : Core.ByteRanges.View → Core.ByteRanges.View → Bool

def Helpers.specified : Helpers := ⟨Core.ByteRanges.valid,overlapOffset,opens,boundsOverlap⟩

def Test.passes (a : Addresses) (test : Test) (h := Helpers.specified) := match test.check with
  | .valid v => (if test.cached then h.open_ else h.valid) (v.range a)
  | .apart v w => !(if test.cached then h.cached else h.overlap) (v.range a) (w.range a)

def passed (a : Addresses) (tests : List Test) (h := Helpers.specified) := tests.all (fun t => t.passes a h)

def Check.required (regions : List Region) : Check → Prop
  | .valid v => v ∈ regions
  | .apart v w => v ∈ regions ∧ w ∈ regions ∧ v ≠ w ∧ (v.writable ∨ w.writable)

instance [DecidablePred (· ∈ rs)] : Decidable (Check.required rs t) := by cases t <;> unfold Check.required <;> infer_instance

/-- Check the operand of each validity test and both operands of every
    alias test. Test order and orientation can vary across wrappers. -/
def Covers (regions : List Region) (tests : List Test) : Prop :=
  (∀ t ∈ tests, t.check.required regions) ∧
  (∀ v ∈ regions, .valid v ∈ tests.map Test.check) ∧
  (∀ v ∈ regions, ∀ w ∈ regions, v ≠ w → v.writable →
    .apart v w ∈ tests.map Test.check ∨ .apart w v ∈ tests.map Test.check)

instance : Decidable (Covers regions tests) := by
  -- Each region has one validity check and up to n−1 separation checks.
  -- Each parsed test names at most two regions.
  let n := regions.length
  let checks := Analysis.indexedMembers (n*n) (tests.map Test.check)
  letI := Analysis.decideMembers checks
  let slots := Analysis.indexedMembers (2*tests.length) regions
  letI := Analysis.decideMembers slots
  unfold Covers
  infer_instance

end Vive.C.Views
