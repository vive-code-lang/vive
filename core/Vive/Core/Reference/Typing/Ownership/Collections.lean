-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.FrameOccupancy.Balance
import Vive.Core.Reference.Typing.Collections

/-! Typed writes into dense and sparse storage conserve all resident owners and the charged capacity. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

theorem Realizes.collection_cost (st : Realizes g f s) (perm : Discards g) (types : HasOperands g op)
    (reads : Reads g f op) (kind : collectionOp op) (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  obtain ⟨_,known,_⟩ := st.derive_collection types.1 reads kind
  have guard : safeOp g.records (row g f) op := by
    have shape := types.1
    cases op <;> first | contradiction | rfl | skip
    case init | sinit =>
      refine storage_write perm types reads (by write_port) ?_ rfl
      simp only [Typing.Shape] at shape
      split at shape <;> try contradiction
      rename_i _ eq
      rw [eq]
      first | exact buffer_asset | exact indexed_asset
    case put | sput =>
      exact bne_iff_ne.mpr (container_distinct (g := g) (by first | exact .inl shape | exact .inr shape)).symm
    case take | stake =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨bne_iff_ne.mpr (container_distinct (g := g) (by first | exact .inl shape | exact .inr shape)).symm,?_⟩
      rw [vacant_fact reads.2.2.2]
      rfl
    case exchangeField => exact bne_iff_ne.mpr shape.1
  have seen := @Realizes.facts Resources.unrestricted _ _ _ #[] st.forget
  rcases chose known with h | h
  · exact storage_balance seen guard ran h
  rcases chose h with h | h
  · exact sparse_balance seen guard ran h
  rcases chose h with h | h
  · cases op <;> try contradiction
    exact reserve_balance ran
  · exact return_octets seen ran h

end Vive.Core.Reference.Typed
