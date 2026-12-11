-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Source
import Vive.Core.ValueInputs.Origin

/-! Staged results and value inputs introduce private storage
    and relocate source labels while keeping their formal profile. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core Prepared

private theorem stages (h : Ready d) (run : StagedResults.expand d = .ok q) : Ready q := by
  cases StagedResults.origin run with
  | unchanged => exact h
  | staged results members _ _ =>
    let src := h.context
    refine ⟨⟨?_,?_,Addresses.move src.labels _⟩,h.regular,h.flat,h.scalar⟩
    · apply src.slots.args.append
      apply src.slots.locals.append
      intro x mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      right; reserved_word "(result"
    intro n mem
    rcases List.mem_append.mp mem with value | result
    · exact src.bindings _ (List.mem_append_left _ value)
    obtain ⟨f,k,rfl⟩ := List.mem_map.mp result
    exact src.slots.args _ (members k)

private theorem copies (h : Ready d) (run : ValueInputs.copyInputs d ns = .ok q) : Ready q := by
  obtain ⟨args,_,_,rfl⟩ := ValueInputs.copy_origin run
  have fresh : Inventory (args.map ValueInputs.localCopy) := by
    intro s mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    right; reserved_word "(value"
  exact ⟨⟨h.context.slots.args.append (h.context.slots.locals.append fresh),h.context.bindings,
    Addresses.move h.context.labels (fun i => i + ns.length)⟩,h.regular,h.flat,h.scalar⟩

theorem values (h : Ready d) (run : ValueInputs.expand d = .ok q) : Ready q := by
  obtain ⟨_,stage,more⟩ := ValueInputs.expansion run
  have v := stages h stage
  rcases more with ⟨_,rfl⟩|⟨_,copy⟩
  · exact v
  · exact copies v copy

end ViveProofs.CoreSyntax.StorageOp.Bound
