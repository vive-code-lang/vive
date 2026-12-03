-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Frame
import Vive.C.Views.Admission

/-! The tuple guard sequence contains the validity check for each
pointer participating in an overlap test. The linked header gives
the same decision for the complete guard as the specified ranges. -/
namespace ViveProofs.ABI.Mapped.Owners.Words

open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Cells)
open Vive.C.Mapped.Owners (Allocator Ledger)
open Vive.C.Scalar (TupleAdapter TupleResult Destinations Store)
open Vive.Compiler.Rendered.Owners (Form Image)
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open ABI.Mapped.Bodies (Holds)

open Vive.C.Views (Helpers)
open Vive.C.Scalar (RangeTest)
open Vive.C.Mapped.Words (passes)
open Vive.Compiler.ValueABI.Rendered (checks required)
open Vive.Core.ByteRanges (resultAt valid)
variable {xs : List Nat} {h : Helpers} {dst : Destinations}

private theorem includes (seen : i ∈ xs) : RangeTest.valid i ∈ checks xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp seen with rfl | other
    · simp [checks]
    · simp [checks,ih other]

private theorem mentioned (seen : RangeTest.apart i j ∈ checks xs) : i ∈ xs ∧ j ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [checks,List.mem_append,List.mem_cons] at seen
    rcases seen with (bad|here)|there
    · cases bad
    · obtain ⟨k,has,eq⟩ := List.mem_map.mp here
      cases eq
      exact ⟨.head _,.tail _ has⟩
    · exact ⟨.tail _ (ih there).1,.tail _ (ih there).2⟩

private theorem single (l : Helpers.Linked h) (ok : ∀ i ∈ xs, valid (resultAt (dst i))) (has : c ∈ checks xs) :
    passes h dst c = passes .specified dst c := by
  cases c with
  | valid i => exact l.valid _
  | apart i j =>
    obtain ⟨a,b⟩ := mentioned has
    exact congrArg Bool.not (l.overlap _ _ (ok i a) (ok j b))

private theorem all_checks (l : Helpers.Linked h) :
    (checks xs).all (passes h dst) = (checks xs).all (passes .specified dst) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro all r hr
    have ok : ∀ i ∈ xs, valid (resultAt (dst i)) := fun i hi => (l.valid _).symm.trans (all (.valid i) (includes hi))
    rw [←single l ok hr]
    exact all r hr
  · intro all r hr
    have ok : ∀ i ∈ xs, valid (resultAt (dst i)) := fun i hi => all (.valid i) (includes hi)
    rw [single l ok hr]
    exact all r hr

theorem ranges_if (l : Helpers.Linked h) (shape : Vive.Compiler.ValueABI.Rendered.Shape a name style n k []) :
    Vive.C.Mapped.Words.admit a words_ dst h = Vive.C.Mapped.Words.admit a words_ dst := by
  have same : a.ranges.all (passes h dst) = a.ranges.all (passes .specified dst) := by
    rw [shape.ranges,required]
    split <;> first | rfl | exact all_checks l
  simp only [Vive.C.Mapped.Words.admit,same]

theorem call_ranges (l : Helpers.Linked h) (im : Image s graph name style output) :
    Vive.C.Mapped.Owners.words im.product values dst caller alloc fuel .specified .specified h =
      Vive.C.Mapped.Owners.words im.product values dst caller alloc fuel := by
  have guard_ := ranges_if (words_ := values) (dst := dst) l im.public_.shape
  simp only [Vive.C.Mapped.Owners.words,Vive.C.Mapped.Words.invoke,im.last,Option.bind_eq_bind,Option.bind,
    im.public_.parsed,guard_]

end ViveProofs.ABI.Mapped.Owners.Words
