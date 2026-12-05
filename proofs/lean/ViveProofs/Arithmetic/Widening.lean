-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Projection
import ViveProofs.Arithmetic.Evaluation

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Surface.Frame

/-- An admitted implicit integer conversion preserves the mathematical input. -/
theorem widening_exact (shapes : RecordShapes) (allowed : shapes.widens u v)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (src : Representable x) (dst : Representable y) (input : x.contains n) :
    (IntOp.mk .cast x.rep y).eval (intWord n) (intWord n) = some (intWord n) := by
  have bounds : y.lo ≤ x.lo ∧ x.hi ≤ y.hi := by
    simp [RecordShapes.widens, source, target, left, right, Id.run] at allowed
    split at allowed
    · cases allowed
    split at allowed
    · cases allowed
    simpa using allowed
  have fit := range_of_contains src input
  simp [IntDomain.contains] at input
  have lower : y.lo ≤ n := by omega
  have upper : n ≤ y.hi := by omega
  rw [eval_eq (.mk .cast x.rep y) n n dst fit fit]
  simp [meaning, checked, lower, upper]

end ViveProofs.Arithmetic
