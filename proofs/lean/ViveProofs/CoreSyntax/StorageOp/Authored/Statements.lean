-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Captures
import ViveProofs.CoreSyntax.Body.Statement

/-! Physical statement expansion creates private call slots.
    Previously scoped local names retain their interpretation. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core
open Vive.Frontend.Body
open Result (bind_ok)

theorem variant_locals (h : Syntax.Variants.matchValue records p line name args = .ok q) : q.locals = p.locals := by
  unfold Syntax.Variants.matchValue at h
  simp only [pure_bind,bind_pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := bind_ok h
  split at h <;> try contradiction
  apply Body.forIn_keeps (inv := fun v : Proc => v.locals = p.locals) rfl _ h
  intro x state prev tr ok
  cases ok; exact prev

private theorem instruction (start : Locals p) (h : appendInstruction resolve p line = .ok q) : Locals q := by
  unfold appendInstruction at h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨_,_,h⟩ := bind_ok h
    split at h
    · exact supplied start h
    · exact staging start h
  case' h_5 => simp only [pure_bind] at h; repeat' split at h
  all_goals try {cases h; exact start}
  all_goals obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h; exact start

theorem statement (start : Locals p) (h : appendStatement resolve records p line = .ok q) : Locals q := by
  unfold appendStatement at h
  simp only [pure_bind,bind_pure] at h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok h; cases h; exact start
  · unfold Locals; rw [variant_locals h]; exact start
  · cases h; exact start
  · exact instruction start h
  · exact concurrent start h
  · obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_ok h
      exact concurrent start h
    · cases h
  · obtain ⟨_,first,h⟩ := bind_ok h
    cases h
    have kept := instruction start first
    exact kept
  · split at h
    · cases h
    split at h
    · split at h
      · split at h <;> cases h
        exact start
      · obtain ⟨_,_,h⟩ := bind_ok h
        split at h <;> cases h
        exact start
      · cases h
    · cases h
  · contradiction
  · split at h
    · split at h
      · obtain ⟨_,_,h⟩ := bind_ok h
        exact instruction start h
      · cases h
    · split at h
      · cases h
      · exact instruction start h
  · cases h; exact start

end ViveProofs.CoreSyntax.StorageOp.Authored
