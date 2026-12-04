-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Working
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Targets
import ViveProofs.CoreSyntax.Decode.Body

/-! The final scope includes private working bindings after
    slot capability resolution. The appended refusal target
    has a private label. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core
open Check (expandRefusals)
open Admission (resolution)
open Inclusion (NamedLabels)

theorem expanded (h : Context d) : Context (expandRefusals d) := by
  unfold expandRefusals
  simp only [Id.run,Id.pure_eq,Id.bind_eq]
  split
  · refine ⟨h.slots,h.bindings,?_⟩
    intro addr m
    rcases List.mem_cons.mp m with rfl | old
    · exact Authored.internal .refusal
    · exact h.labels _ old
  · exact h

theorem uses (h : Inventory xs) : Inventory (xs.map (Slot.resolveUses rs)) := by
  intro t mem
  obtain ⟨s,old,rfl⟩ := List.mem_map.mp mem
  exact h s old

theorem scope (p s prep) (h : Context prep.decl) :
    Scope (resolution p s prep).input ∧ NamedLabels (resolution p s prep).labels := by
  have e := expanded h
  change Scope (ValueInputs.bodyScope (resolution p s prep).decl) ∧ _
  refine ⟨working ?_ e.bindings,?_⟩
  · exact (uses e.slots.args).append (uses e.slots.locals)
  · rw [Decode.label_index]
    exact Inclusion.indexed e.labels

end ViveProofs.CoreSyntax.StorageOp.Prepared
