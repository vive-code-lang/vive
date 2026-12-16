-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Addresses
import ViveProofs.CoreSyntax.StorageOp.Prepared.Build

/-! The builder publishes its generated suffix after the
    original header and locals. Rebased labels keep their names. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check.Elaboration
open Result (bind_ok)

private theorem added (h : Allocated b) (i : Nat) : Inventory (b.slots.extract i b.slots.size).toList := by
  rw [Array.toList_extract,List.extract,List.take_of_length_le (by simp)]
  exact Inventory.suffix h i

theorem finish (h : Context d) (base : Inventory originals) (fresh : Allocated b) :
    Context (b.finish d originals starts).decl := by
  refine ⟨h.slots.args.append (base.append (added fresh _)),h.bindings,?_⟩
  exact Addresses.move h.labels (fun pc => b.initializers.size + starts[pc]?.getD (b.lines.size + (pc - d.body.size)))

theorem prepared (env : FieldsNamed p.records) (ctx : Context d) (old : Inventory (results.originals d))
    (ok : prepare p calls methods d results = .ok done) : Context done.decl := by
  unfold prepare prepareWithLabels at ok
  split at ok
  · simp only [pure_bind] at ok
    obtain ⟨⟨b,starts⟩,run,ok⟩ := bind_ok ok
    obtain ⟨places,found,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    cases ok
    have slots := lines env (working ctx.slots ctx.bindings) run
    have checked := Check.PlaceOperands.Builder.priorityPlaces_preserves found Frame slots
      (fun prior hit => path env prior hit)
    exact finish (b := {b with toBuilder := places}) ctx old checked
  · cases ok; exact ctx

end ViveProofs.CoreSyntax.StorageOp.Prepared
