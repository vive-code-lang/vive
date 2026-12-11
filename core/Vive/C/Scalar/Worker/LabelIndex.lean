-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.C.Scalar.Syntax

namespace Vive.C.Scalar.Worker

/-- Reuse a worker's first-block lookup throughout a validation pass. -/
structure LabelIndex (w : Worker B V) where
  get : String → Option B
  exact : get = w.fetch

/-- A short list is cheaper to scan than to hash. Inspect one position
    so selecting the lookup method never counts a long input. -/
def LabelIndex.short (labels : List α) := (labels[8]?).isNone

def labelIndex (w : Worker B V) : LabelIndex w :=
  if LabelIndex.short w.blocks then ⟨w.fetch,rfl⟩
  else
    let rows := Analysis.Associations.table w.blocks
    ⟨(rows[·]?), funext (Analysis.Associations.lookup_table w.blocks)⟩

def LabelIndex.read {w : Worker B V} (labels : LabelIndex w) (label : String) :
    Option {block : B // w.fetch label = some block} :=
  match h : labels.get label with
  | none => none
  | some b => some ⟨b,labels.exact ▸ h⟩

end Vive.C.Scalar.Worker
