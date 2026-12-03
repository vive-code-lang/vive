-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Span.Finish
import ViveProofs.Renderer.Ordered.Span.Encoding

/-! # C span preflight

    Inspect the actual offset and span helpers in the supplied runtime
    header. For a nonempty range the C preflight accepts exactly when
    its initial signed address calculation is representable and the
    optimizer's mathematical span fits. Every lap then has an
    in-bounds window of the declared byte width. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.C.Scalar.Ordered.Span
variable {a : Arguments} {s : Vive.Core.Loops.Span}

theorem accepted (code : Checked header) (shape : Describes a s) :
    code.run a = some true ↔ a.count = 0 ∨ (representable a ∧ s.fits a.base.toNat a.count.toNat a.extent.toNat) := by
  rw [evaluated,Option.some.injEq,shape.accepts]

theorem covers (code : Checked header) (shape : Describes a s) (ran : code.run a = some true) (lap : k < a.count.toNat) :
    0 ≤ s.index a.base.toNat k ∧ s.index a.base.toNat k + s.width ≤ (a.extent.toNat : Int) := by
  rcases (accepted code shape).mp ran with empty | ⟨_,ok⟩
  · simp [empty] at lap
  · exact s.covers ok lap

theorem sourceSpan (code : Checked header) (valid : encodable s) (base count extent : UInt64)
    (ready : code.run (arguments s base count extent) = some true) (lap : k < count.toNat) :
    0 ≤ s.index base.toNat k ∧ s.index base.toNat k + s.width ≤ (extent.toNat : Int) :=
  covers code (describes s valid base count extent) ready lap

theorem bytes (count extent base : UInt64) :
    (contiguous count extent base).accepts = true ↔ count = 0 ∨ base.toNat + count.toNat ≤ extent.toNat := by
  let a := contiguous count extent base
  have top := UInt64.toNat_lt base
  have src : a.source = some base := (source_exact ..).mpr (by simp [a,contiguous,representable,address,Runtime.signed,top])
  change a.accepts = true ↔ _
  rw [Arguments.accepts,src]
  by_cases empty : count = 0
  · simp [a,contiguous,empty]
  have pos : 0 < a.count.toNat := by
    have : count.toNat ≠ 0 := fun h => empty (UInt64.toNat_inj.mp h)
    exact Nat.pos_of_ne_zero this
  simp only [Bool.or_eq_true,beq_iff_eq,Option.any_some,admitted pos]
  simp [a,contiguous,empty,bound,distance,room]
  change 0 < count.toNat at pos
  omega

theorem unit (code : Checked header) (count extent base : UInt64) :
    code.run (contiguous count extent base) = some (decide (count = 0 ∨ base.toNat + count.toNat ≤ extent.toNat)) := by
  rw [evaluated]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using bytes count extent base)

end ViveProofs.Renderer.Ordered.Span
