-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered
import ViveProofs.Renderer.Copying.Ordered.Algorithm

/-! # Ordered copies with overlapping mutable byte ranges

    The runtime helper implements one snapshot read followed by one
    write per element, in the requested order. A short displacement
    can split an element between already written and original bytes.
    A displacement at least the element width permits doubling a
    completed period. Every constituent disjoint copy stays inside
    the supplied regions. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

open Vive.Core.ByteRanges (valid)
variable {a : Arguments} {k : Nat}

structure Fits (a : Arguments) (count : Nat) : Prop where
  read : valid a.left
  write : valid a.right
  positive : 0 < a.width.toNat
  buffer : a.width.toNat ≤ 8
  bytes : count * a.width.toNat = a.n.toNat

theorem execution (fit : Fits a k) :
    Corresponds a.region (schedule positions a.region a.width.toNat) (original (α := α) a.region a.width.toNat k) :=
  algorithm (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _) fit.positive fit.buffer fit.bytes

theorem linked (ok : Vive.C.Copying.Ordered.Checked header) (fit : Fits a k) (heap : Bytes α) :
    invoke header a heap = some (original a.region a.width.toNat k heap) := by
  obtain ⟨cs,calls,_,effect⟩ := (execution (α := α) fit).realizes
  have library : read header = some expected := ok.1
  simp only [invoke,library,ok.2,bind,Option.bind,calls]
  exact congrArg some (effect heap)

end ViveProofs.Renderer.Copying.Ordered
