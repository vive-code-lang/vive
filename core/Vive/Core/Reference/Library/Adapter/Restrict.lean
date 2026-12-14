-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Specialize

namespace Vive.Core.Reference.Library.Adapter

/-- Check the original paths on the subset of inputs satisfying the predicate. -/
def Family.restrict (c : Family (spec : I → Call) K W V p) (a : I → Prop) :
    Family (fun x : Subtype a => spec x.val) K W V p where
  all := c.all
  covers := c.covers
  input k := Subtype (a ∘ c.request k)
  request k x := ⟨c.request k x.val,x.property⟩
  complete i := by
    obtain ⟨k,x,h⟩ := c.complete i.val
    exact ⟨k,⟨x,by rw [Function.comp_apply,h];exact i.property⟩,Subtype.ext h⟩
  world k := c.world k ∘ Subtype.val
  pattern := c.pattern
  meaning k x := c.meaning k x.val
  reader k := (c.reader k).specialize Subtype.val

end Vive.Core.Reference.Library.Adapter
