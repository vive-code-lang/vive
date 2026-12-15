-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Words.Frame
import Vive.C.Views.Admission

/-! The tuple guard sequence contains the validity check for each
pointer participating in an overlap test. The linked header gives
the same decision for the complete guard as the specified ranges. -/
namespace ViveProofs.ABI.Mapped.Words

open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Cells)
open Vive.C.Scalar (TupleAdapter TupleResult Destinations Store)
open Vive.Compiler.Rendered.MappedWords (Form)
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open ABI.Mapped.Bodies (Holds)

open Vive.C.Views (Helpers)
open Vive.C.Scalar (RangeTest)
open Vive.C.Mapped.Words (passes)
open Vive.Compiler.ValueABI.Rendered (checks required)
open Vive.Core.ByteRanges (resultAt valid)
variable {xs : List Nat} {h : Helpers} {dst : Destinations}

private theorem all_checks (l : Helpers.Linked h) :
    (checks xs).all (passes h dst) = (checks xs).all (passes .specified dst) := by
  apply Bool.eq_iff_iff.mpr
  apply Iff.trans (Tuple.linked_checks (dst := dst) xs _ (fun _ => l.valid _) ?_)
  · exact (Tuple.linked_checks xs _ (fun _ => rfl) (fun _ _ _ _ => rfl)).symm
  · intro i j a b
    exact congrArg Bool.not (l.overlap _ _ a b)

theorem ranges_if (l : Helpers.Linked h) (shape : Vive.Compiler.ValueABI.Rendered.Shape a name style n k tests) :
    Vive.C.Mapped.Words.admit a words_ dst h = Vive.C.Mapped.Words.admit a words_ dst := by
  have same : a.ranges.all (passes h dst) = a.ranges.all (passes .specified dst) := by
    rw [shape.ranges,required]
    split <;> first | rfl | exact all_checks l
  simp only [Vive.C.Mapped.Words.admit,same]

end ViveProofs.ABI.Mapped.Words
