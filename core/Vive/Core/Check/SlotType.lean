-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Lookup
import Vive.Core.IR.ObjectQueries

/-! Admit declared or generated slots, including the C layout of typed views. -/
namespace Vive.Core.Check

/-- Each reader agrees with the direct check, including errors. -/
structure SlotChecks (rs : List Record) where
  record : RecordIndex rs := .direct _
  product : {check : Ty → Result Bool // check = ObjectShape.allBitsValid rs} := ⟨_,rfl⟩

theorem SlotChecks.eq_direct (types : SlotChecks rs) : types = {} := by
  obtain ⟨names,⟨_,rfl⟩⟩ := types
  have direct : names = RecordIndex.direct rs := Subtype.ext names.lookup_eq
  rw [direct]

@[inline] def checkSlotType (p : Program) (params : List String) (ty : Ty)
    (types : SlotChecks p.records := {}) : Result Unit :=
  match ty with
  | .host kind => checkHostKind types.record.val kind
  | .span | .bytes | .mutbytes | .packedBytes .. | .slice .bytes => pure ()
  | .view _ t => do
    validType types.record.val params false t
    discard (types.product.val t)
  | .ref t | .slice t => validType types.record.val params false t
  | t => validType types.record.val params true t

end Vive.Core.Check
