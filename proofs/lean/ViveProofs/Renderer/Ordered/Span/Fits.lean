-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.IterationProof
import ViveProofs.Renderer.Ordered.Span.Geometry

/-! Relate the actual preflight to the optimizer's signed source
    span. If the first multiplication cannot be represented, the
    worker falls back before adjusting the product by its offset. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.C.Scalar.Ordered.Span
open Renderer.Ordered.Runtime (signed)
variable {a : Arguments} {first : UInt64}

def Describes (a : Arguments) (s : Vive.Core.Loops.Span) :=
  s.width = a.width.toNat ∧ s.scale = signed a.subtractBase a.scale.toNat ∧
    s.offset = signed a.subtractOffset a.offset.toNat ∧ s.step = signed a.down a.step.toNat

private theorem times (neg : Bool) (x y : Nat) : signed neg x * (y:Int) = signed neg (y*x) := by
  cases neg <;> simp [signed,Int.mul_comm,Int.neg_mul,Int.mul_neg]

theorem Describes.index (h : Describes a s) (i : Nat) :
    s.index a.base.toNat i = address a + signed a.down (i*a.step.toNat) := by
  rw [Vive.Core.Loops.Span.index,h.2.1,h.2.2.1,h.2.2.2,times,times]
  rfl

theorem Describes.zero (h : Describes a s) : s.index a.base.toNat 0 = address a := by
  rw [h.index]; simp [signed]

theorem Describes.fits (h : Describes a s) (more : 0 < a.count.toNat) (eq : (first.toNat : Int) = address a) :
    s.fits a.base.toNat a.count.toNat a.extent.toNat = true ↔ bound a first := by
  have small : a.extent.toNat < UInt64.size := UInt64.toNat_lt _
  have nonzero : a.count.toNat ≠ 0 := by omega
  simp only [Vive.Core.Loops.Span.fits,h.zero,h.index,←eq,h.1,beq_eq_false_iff_ne.mpr nonzero,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,small,true_and]
  unfold bound room distance
  cases a.down <;> simp only [signed,Bool.false_eq_true,↓reduceIte] <;> omega

theorem Describes.accepts (h : Describes a s) :
    a.accepts = true ↔ a.count = 0 ∨ (representable a ∧ s.fits a.base.toNat a.count.toNat a.extent.toNat = true) := by
  by_cases z : a.count = 0
  · simp [Arguments.accepts,z]
  have more : 0 < a.count.toNat := by
    have : a.count.toNat ≠ 0 := fun h => z (UInt64.toNat_inj.mp h)
    omega
  simp only [Arguments.accepts,beq_eq_false_iff_ne.mpr z,Bool.false_or,z,false_or]
  constructor
  · intro ok
    cases val : a.source with
    | none => simp [val] at ok
    | some first =>
      obtain ⟨valid,eq⟩ := (source_exact ..).mp val
      exact ⟨valid,(h.fits more eq).mpr ((admitted more).mp (by simpa [val] using ok))⟩
  · rintro ⟨valid,ok⟩
    obtain ⟨lo,hi⟩ := s.covers ok more
    rw [h.zero] at lo hi
    have := UInt64.toNat_lt a.extent
    have size : (address a).toNat < 2^64 := by omega
    let first := (address a).toNat.toUInt64
    have eq : (first.toNat : Int) = address a := by rw [UInt64.toNat_ofNat_of_lt' size]; omega
    have val := (source_exact a first).mpr ⟨valid,eq⟩
    simp only [val,Option.any_some]
    exact (admitted more).mpr ((h.fits more eq).mp ok)

end ViveProofs.Renderer.Ordered.Span
