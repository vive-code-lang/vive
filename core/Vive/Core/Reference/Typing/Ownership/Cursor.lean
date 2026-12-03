-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.FrameOccupancy.Balance
import Vive.Core.Reference.Typing.Cursor

/-! Compaction moves the buffer charge into and out of the cursor while preserving every owner. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

private theorem cursor_asset : ¬ Inert rs (.compact t) := by
  intro h
  have held : Shaped rs (layout rs (.compact t)) (.compact 1 (Compaction.startAt #[] 0)) :=
    .cursor (by rw [Compaction.startAt_contents]; simp)
  have units := h.value .capacity _ held
  simp [Asset.quota,Compaction.startAt_contents] at units

theorem Realizes.cursor_cost (st : Realizes g f s) (perm : Discards g) (types : HasOperands g op)
    (reads : Reads g f op) (kind : cursorOp op) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  have seen := st.facts (args := #[])
  by_cases move : cursorMove op
  case neg =>
    obtain ⟨_,known,_⟩ := st.derive_walk types reads kind move
    exact (FrameOccupancy.Composition.compact_sound seen ran known).cost enough
  case pos =>
    have balance (ok : (FrameOccupancy.Composition.compact g.records (row g f) op).isSome) : Ownership.Step s m out := by
      obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp ok
      exact (FrameOccupancy.Composition.compact_sound seen ran e).cost enough
    have shape := types.1
    have refs := sources reads
    cases op <;> try contradiction
    case' compactOpen d i _ => skip
    case' compactClose d i => skip
    all_goals
      obtain ⟨what,target⟩ := shape
      split at what <;> try contradiction
      rename_i elem buffer
      rw [buffer] at target
      have cur := (Option.some.inj target).symm
      have ne : i ≠ d := by rintro rfl; rw [buffer] at cur; contradiction
      have clean := storage_write perm types reads (i := d) (by write_port)
        (by first | rw [cur]; exact cursor_asset | rw [buffer]; exact buffer_asset) rfl
      operand_facts at refs
      apply balance
      simp [FrameOccupancy.Composition.compact,refs,buffer,cur,layout,ne,clean]

end Vive.Core.Reference.Typed
