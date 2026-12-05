-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Projection
import Vive.Core.Optimize.Loops.Bulk
import ViveProofs.Arithmetic.Evaluation

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Surface.Frame

private theorem cast_exact (fit : InRange r n) (dst : Representable d)
    (lower : d.lo ≤ n) (upper : n ≤ d.hi) :
    (IntOp.mk .cast r d).eval (intWord n) (intWord n) = some (intWord n) := by
  rw [eval_eq (.mk .cast r d) n n dst fit fit]
  simp [meaning, checked, lower, upper]

/-- Every checked conversion traversed by a bulk transfer is an identity
    on the range supplied by its load, even if the types narrow. -/
theorem load_cast_exact (allowed : Loops.Ordered.preservesLoad layout rep d)
    (dst : Representable d) (input : 0 ≤ n ∧ n ≤ (layout.maxValue.toNat : Int)) :
    (IntOp.mk .cast rep d).eval (intWord n) (intWord n) = some (intWord n) := by
  have low : rep.lower ≤ 0 := by
    obtain ⟨signed, width⟩ := rep
    cases signed <;> cases width <;> decide
  simp [Loops.Ordered.preservesLoad] at allowed
  apply cast_exact (dst := dst)
  · unfold InRange
    omega
  · omega
  · omega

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
  exact cast_exact fit dst (by omega) (by omega)

end ViveProofs.Arithmetic
