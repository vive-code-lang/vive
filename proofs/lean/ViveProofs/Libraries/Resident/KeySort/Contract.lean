-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Capture

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

open FrameOccupancy.Composition

def Operation.meaning (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) : Operation → Prop
  | .direction => ∃ fuel tag, Returns p pol fuel (Machine.frame q (Direction.args v none)) m true
      (Direction.args v (some tag)) m ∧ Direction.Matches v tag
  | .permutation => ∃ fuel out after, Returns p pol fuel (Machine.frame q (Planning.args v none)) m out.isSome
      (Planning.args v out) after ∧ Planning.Answer v pol m out after
  | .sort => ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (Sorting.args v v.data)) m ok
      (Sorting.args v ys) after ∧ Sorting.Outcome v pol m ok ys after

/-- An ordinary selected vector of products orders by its first
    field with the declared structural key. The payload is carried
    intact and needs no ordering operation. -/
theorem Header.correct [Resources] (h : Header rs p q op) (cap : Nat) (xs : Storage) (len : xs.size < UInt64.size)
    (typed : ∀ i, i < xs.size → Shaped rs (layout rs h.elem) (contents xs i))
    (sizes : ∀ i, i < xs.size → h.projection.Sized (key (contents xs i))) :
    op.meaning p pol q (h.rows cap xs len typed sizes) m := by
  let v := h.rows cap xs len typed sizes
  cases op with
  | direction => exact Direction.worker (v := v) h.worker
  | permutation => exact Planning.worker (v := v) h.worker
  | sort => exact Sorting.worker (v := v) h.worker

end ViveProofs.Libraries.Resident.KeySort
