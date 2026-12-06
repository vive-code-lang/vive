-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Tagged
import Vive.Core.Check.Flow.Products.Unpack
import ViveProofs.Typing.Producer.Invocations

/-! A procedure issued by the compiler uses the same anchored product
    declarations and the same parent indices as its allocated frame. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem Issued.aggregates (made : Issued q c t) (names : Names q.decl)
    (records : Check.SameLookup c.scope.program.records p.records) :
    Check.Flow.Product.Matched c.scope (env p q.decl plan) where
  toParents := made.parents names records
  places := (made.products records).places
  record := (made.products records).record
  origins := fun i => (made.origins i).symm
  live := fun i => by simpa using congrArg (fun s : Slot => s.live) (made.home (p := p) (plan := plan) i).symm
  indexed := rfl
  width := by simpa [Admission.layout,env] using congrArg List.length made.layout

end ViveProofs.Typing.Producer
