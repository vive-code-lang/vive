-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Scope
import Vive.Core.Check.Elaboration.Builder

/-! A pooled byte literal and a scalar literal each use a
    private slot, including when earlier entries are reused. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check.Elaboration
open Result (bind_ok)

abbrev Allocated (b : Builder) := Inventory b.slots.toList

private theorem fresh_literal (sz : (ByteLiterals.bind pool data loc).2.size ≠ pool.size) :
    Spelling (ByteLiterals.bind pool data loc).2.back!.name := by
  unfold ByteLiterals.bind at *
  split <;> rename_i h
  · rw [h] at sz; contradiction
  · simp only [Array.back!_push]
    right; reserved_word "(byte"

theorem literal {b out : Builder} (start : Allocated b) (ok : b.literal d line token = .ok (out,name)) :
    Allocated out := by
  simp only [Builder.literal,pure_bind] at ok
  split at ok
  · obtain ⟨v,_,ok⟩ := bind_ok ok
    generalize eq : ByteLiterals.bind b.byteLiterals v line.location = pair at ok
    obtain ⟨k,pool⟩ := pair
    split at ok
    · cases Except.ok.inj ok; exact start
    rename_i added
    have here := fresh_literal (pool := b.byteLiterals) (data := v) (loc := line.location) (by simpa [eq] using added)
    rw [eq] at here
    cases Except.ok.inj ok
    exact Inventory.push start here
  obtain ⟨v,_,ok⟩ := bind_ok ok
  cases v with
  | none => cases ok; exact start
  | some n =>
    dsimp only at ok
    split at ok
    · cases ok; exact start
    · cases ok; apply Inventory.push start; right; reserved_word "(call"

end ViveProofs.CoreSyntax.StorageOp.Prepared
