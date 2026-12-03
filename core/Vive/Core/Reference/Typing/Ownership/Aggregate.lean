-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.FrameOccupancy.Balance
import Vive.Core.Reference.Typing.Aggregate

/-! Constructor transfers preserve the assets of every field in either direction. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

theorem Realizes.product_cost (st : Realizes g f s) (forms : RecordForms g.records) (tags : WordTags g.records)
    (perm : Discards g) (types : HasOperands g op) (reads : Reads g f op) (kind : aggregateOp op)
    (enough : Asset.capacity.frame s ≤ m.held) (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  obtain ⟨_,known,_⟩ := st.derive_product forms tags types reads kind
  have seen := @Realizes.facts Resources.unrestricted _ _ _ #[] st.forget
  rcases chose known with known | known
  · refine products seen ?_ ran known
    have shape := types.1
    cases op <;> try contradiction
    case pack | inject =>
      exact ⟨(List.nodup_cons.mp shape.1).2,st.room perm types reads (by write_port; simp) rfl⟩
    case' caseOf _ _ _ borrow => cases borrow <;> try contradiction
    all_goals
      refine ⟨shape.1,fun i hit => st.room perm types reads ?_ rfl⟩
      write_port
      simp [hit]
  · exact (FrameOccupancy.Composition.variants_sound (st.facts (args := #[])) ran known).cost enough

end Vive.Core.Reference.Typed
