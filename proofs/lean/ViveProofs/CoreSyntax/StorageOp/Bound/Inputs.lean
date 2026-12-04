-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Source
import Vive.Core.Check.Declared.Working.Inputs

/-! Staged results and value inputs introduce private storage
    and relocate source labels while keeping their formal profile. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core Prepared
open Result (bind_ok forIn_inv)

private theorem stages (h : Ready d) (run : StagedResults.expand d = .ok q) : Ready q := by
  simp only [StagedResults.expand,pure_bind] at run
  repeat' first | split at run | contradiction | obtain ⟨_,_,run⟩ := bind_ok run
  all_goals cases run; try exact h
  let src := h.context
  refine ⟨⟨?_,?_,?_⟩,h.regular,h.flat,h.scalar⟩
  · apply src.slots.args.append
    apply src.slots.locals.append
    intro x mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    right; reserved_word "(result"
  · intro n mem
    rcases List.mem_append.mp mem with value | result
    · exact src.bindings _ (List.mem_append_left _ value)
    · obtain ⟨f,k,rfl⟩ := List.mem_map.mp result
      exact src.slots.args _ (List.mem_filter.mp k).1
  · intro addr mem
    obtain ⟨⟨n,i⟩,old,rfl⟩ := List.mem_map.mp mem
    exact src.labels (n,i) old

private theorem copies (h : Ready d) (run : ValueInputs.copyInputs d ns = .ok q) : Ready q := by
  obtain ⟨⟨cs,init⟩,loop,run⟩ := bind_ok run
  cases run
  have fresh : Inventory cs.toList := by
    apply forIn_inv loop (fun x => Inventory x.1.toList) (by simp [Inventory])
    intro n _ state _ old ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    apply Inventory.push old
    right; reserved_word "(value"
  exact ⟨⟨h.context.slots.args.append (h.context.slots.locals.append fresh),h.context.bindings,
    Addresses.move h.context.labels (fun i => i + init.size)⟩,h.regular,h.flat,h.scalar⟩

theorem values (h : Ready d) (run : ValueInputs.expand d = .ok q) : Ready q := by
  obtain ⟨_,first,run⟩ := bind_ok run
  have v := stages h first
  simp only [pure_bind] at run
  split at run
  · cases run; exact v
  split at run <;> try contradiction
  split at run <;> try contradiction
  exact copies v run

end ViveProofs.CoreSyntax.StorageOp.Bound
