-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.FrameOccupancy.Balance
import Vive.Core.Reference.Typing.Views

/-! Opening a typed borrow preserves the owner in its source slot. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

theorem Realizes.view_cost (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (kind : viewOp op) (enough : Asset.capacity.frame s ≤ m.held) (ran : runOp policy s m op = .ok out) :
    Ownership.Step s m out := by
  obtain ⟨_,known,_⟩ := st.derive_view types reads kind
  rcases chose known with hit | hit
  · refine projections (@Realizes.facts Resources.unrestricted _ _ _ #[] st.forget) ?_ ran hit
    have shape := types.1
    cases op <;> try contradiction
    case borrow =>
      obtain ⟨_,_,want⟩ := Option.map_eq_some.mp shape
      exact row_disposable (st.write_bound types (by write_port)) (by rw [← want]; rfl)
    case borrowCell =>
      obtain ⟨_,want,_⟩ := cell_type shape
      exact row_disposable (st.write_bound types (by write_port)) (by rw [want]; rfl)
  · exact (FrameOccupancy.Composition.slices_sound (st.facts (args := #[])) ran hit).cost enough

end Vive.Core.Reference.Typed
