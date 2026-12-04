-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Binding
import ViveProofs.Inference.Origins.Synthetic
import ViveProofs.Effects.Package.Claims.Frames

/-! Synthetic physical call headers have no source variable bindings. A visible lexical edge therefore belongs to the original declaration bundle. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open Effects.Package.Claims (Imports)
open Std (HashSet)

private def Headers (xs : Imports) := ∀ x ∈ xs, HeaderOnly x.1.name x.1.value

private theorem loop {act : String → Imports → Id (ForInStep Imports)} {xs : List String} (ok : Headers state)
    (step : ∀ n prev, Headers prev → ∃ out, act n prev = .yield out ∧ Headers out) : Headers (Id.run (forIn xs state act)) := by
  induction xs generalizing state with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨_,eq,holds⟩ := step x state ok
    rw [List.forIn_cons,eq]
    exact ih holds

theorem imports (member : x ∈ valueImports ctx unit lookup_) : HeaderOnly x.1.name x.1.value := by
  suffices Headers (valueImports ctx unit lookup_) from this _ member
  unfold valueImports
  dsimp only [Id.run,Bind.bind,pure]
  rw [HashSet.forIn_eq_forIn_toList]
  apply loop (state := #[]) (by simp [Headers])
  intro n prev valid
  dsimp only
  repeat' first | split | exact ⟨prev,rfl,valid⟩
  rename_i d proof
  refine ⟨_,rfl,?_⟩
  intro y hit
  rcases Array.mem_push.mp hit with old|rfl
  · exact valid y old
  · change HeaderOnly d.name d.value
    exact frame_signature proof

theorem HeaderOnly.absurd (h : HeaderOnly d.name d.value) (e : Binds d k t) : False := by
  rcases e with e|⟨_,_,impl,_⟩
  · exact h.no_edge e
  · obtain ⟨_,fn,_⟩ := h
    cases fn.symm.trans impl

theorem retained {scope : LocalUnits.FileScope}
    (has : d ∈ (LocalUnits.bundle (Effects.Package.Prototypes.bodies m raw) (scope.imports raw env deps)).declarations)
    (hit : Binds d k token_) : d ∈ raw.declarations := by
  rcases Array.mem_append.mp has with here|extra
  · exact (Effects.Package.Prototypes.mem_body.mp here).1
  obtain ⟨row,mem,rfl⟩ := Array.mem_map.mp extra
  exact (HeaderOnly.absurd (imports mem) hit).elim

end Package

end ViveProofs.Inference.Origins
