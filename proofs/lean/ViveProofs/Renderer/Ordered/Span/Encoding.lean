-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Span.Fits

/-! Signed coefficients are supplied to the C helper as a sign and
    an unsigned magnitude. Recover the optimizer's original span
    when each field is representable in the argument type. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.Core
open Vive.C.Scalar.Ordered.Span
open Renderer.Ordered.Runtime (signed)

def arguments (s : Loops.Span) (base count extent : UInt64) : Arguments :=
  ⟨count,extent,s.width.toUInt64,base,s.scale < 0,s.scale.natAbs.toUInt64,
    s.offset < 0,s.offset.natAbs.toUInt64,s.step < 0,s.step.natAbs.toUInt64⟩

def encodable (s : Loops.Span) :=
  s.width < 2^64 ∧ s.scale.natAbs < 2^64 ∧ s.offset.natAbs < 2^64 ∧ s.step.natAbs < 2^64

theorem restore (d : Int) (fits : d.natAbs < 2^64) : signed (d < 0) d.natAbs.toUInt64.toNat = d := by
  rw [UInt64.toNat_ofNat_of_lt' fits,signed]
  cases d <;> simp <;> omega

theorem describes (s : Loops.Span) (valid : encodable s) (base count extent : UInt64) :
    Describes (arguments s base count extent) s :=
  ⟨(UInt64.toNat_ofNat_of_lt' valid.1).symm,(restore s.scale valid.2.1).symm,
    (restore s.offset valid.2.2.1).symm,(restore s.step valid.2.2.2).symm⟩

end ViveProofs.Renderer.Ordered.Span
