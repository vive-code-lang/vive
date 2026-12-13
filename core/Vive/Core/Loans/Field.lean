-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object
import Vive.Core.IR.LoanOrigin

namespace Vive.Core

/-- Offsets into a single row. A projected field may span an inline array. -/
structure FieldRange where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

def FieldRange.apart (a b : FieldRange) := a.stop ≤ b.start || b.stop ≤ a.start

/-- Different columns never overlap, even if each row index is chosen
    by a separate effectful expression. -/
theorem FieldRange.disjoint {a b : FieldRange} (left : a.stop ≤ stride) (right : b.stop ≤ stride)
    (sep : a.apart b) (i j : Nat) :
    i*stride + a.stop ≤ j*stride + b.start ∨ j*stride + b.stop ≤ i*stride + a.start := by
  rcases Nat.lt_trichotomy i j with less | rfl | more
  · have room := Nat.mul_le_mul_right stride less
    rw [Nat.succ_mul] at room
    omega
  · simp [apart] at sep
    omega
  · have room := Nat.mul_le_mul_right stride more
    rw [Nat.succ_mul] at room
    omega

def ObjectShape.Projection.range (pr : ObjectShape.Projection) : FieldRange :=
  ⟨pr.offset,pr.offset + pr.count * pr.layout.size⟩

inductive LoanField where
  | member (ordinal : Nat)
  | range (bytes : FieldRange)
  deriving DecidableEq, Repr, Inhabited

abbrev FrameLoan := LoanOrigin Nat (Option LoanField)

end Vive.Core
