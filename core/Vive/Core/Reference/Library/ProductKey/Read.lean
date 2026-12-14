-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Fields
import Vive.Core.Reference.Library.ProductKey.Layout

namespace Vive.Core.Reference.Library.ProductKey

def Fields.domain (r : Fields) : Domain where
  Key := r.Key
  ops := r.layout.operations
  stream := r.stream
  zero := r.zero
  folded := r.folded
  unique a b u v := by rw [r.layout.same];exact r.unique a b u v

mutual
  def read? (p : Checked) : Ty → Option Domain
    | .word => some scalar
    | .owner => some owner
    | .octet => some (integer .octet)
    | .integer d => some (integer d.storage)
    | .named key args => do
      let some r := p.findRecord? key | none
      let row ← fields? p ((r.fieldsAt args).map (·.ty))
      some row.domain
    | _ => none
  partial_fixpoint

  def fields? (p : Checked) : List Ty → Option Fields
    | [] => some Fields.empty
    | t::ts => do
      let x ← read? p t
      let xs ← fields? p ts
      some (Fields.cons x xs)
  partial_fixpoint
end

end Vive.Core.Reference.Library.ProductKey
