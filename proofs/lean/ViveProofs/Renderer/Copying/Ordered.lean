-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered
import ViveProofs.Renderer.Copying.Ordered.Algorithm
import ViveProofs.Renderer.Views.Runtime.Overlap

/-! # Ordered copies with overlapping mutable byte ranges

    The runtime helper implements one snapshot read followed by one
    write per element, in the requested order. A short displacement
    can split an element between already written and original bytes.
    A displacement at least the element width permits doubling a
    completed period. Every constituent disjoint copy stays inside
    the supplied regions. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

open Vive.Core.ByteRanges (valid no_overlap_iff overlapOffset_eq)
variable {a : Arguments} {k : Nat} {clang : Bool}

structure Fits (a : Arguments) (count : Nat) : Prop where
  read : valid a.left
  write : valid a.right
  positive : 0 < a.width.toNat
  buffer : a.width.toNat ≤ 8
  bytes : count * a.width.toNat = a.n.toNat

theorem execution (fit : Fits a k) (helpers : Vive.C.Scalar.Helpers) :
    Corresponds a.region ((reference clang).calls helpers a) (original (α := α) a.region a.width.toNat k) := by
  have query := Renderer.Views.Runtime.overlap_valid (h := helpers) clang fit.write fit.read
  unfold Runtime.calls
  change Corresponds _ (schedule positions _ _ _) _
  change ((reference clang).overlap.eval helpers _).map Prod.fst = some _ at query
  rw [query,overlapOffset_eq fit.write fit.read]
  apply algorithm (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _) fit.positive fit.buffer fit.bytes
  rw [no_overlap_iff]
  simp [Vive.Core.ByteRanges.View.loan,Vive.Memory.Span.disjoint,Disjoint,Arguments.left,Arguments.right,Arguments.region]
  omega

theorem linked (ok : Vive.C.Copying.Ordered.Checked clang header) (fit : Fits a k) (helpers : Vive.C.Scalar.Helpers)
    (heap : Bytes α) :
    invoke header clang helpers a heap = some (original a.region a.width.toNat k heap) := by
  obtain ⟨cs,calls,_,effect⟩ := (execution (α := α) (clang := clang) fit helpers).realizes
  rw [invoke,ok]
  simp only [bind,Option.bind,calls]
  exact congrArg some (effect heap)

end ViveProofs.Renderer.Copying.Ordered
