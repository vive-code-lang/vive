-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Origin
import ViveProofs.Diagnostics.Editor.State.Observed

/-! Validation provenance for every current problem during an arbitrary client transcript. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

private theorem ready (h : Complete s) (c : Option String) : Ready s c := by
  intro k f opened has
  obtain ⟨⟨uri,j⟩,diag⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨source⟩ := h.grounded k f _ _ opened diag
  cases c <;> simp [affected,source.rejected]

private theorem put_ready (h : Complete s) : Ready (put s key entry) (some key) := by
  intro k f opened has
  by_cases eq : key = k
  · simp [affected,eq]
  · simp [put,Std.HashMap.getElem?_insert,eq] at opened
    exact ready h _ k f opened has

private theorem erase_ready (h : Complete s) : Ready {s with docs := s.docs.erase key} (some key) := by
  intro k f opened has
  by_cases eq : key = k
  · simp [affected,eq]
  · simp [Std.HashMap.getElem?_erase,eq] at opened
    exact ready h _ k f opened has

theorem Complete.notify (h : Complete s) (run : Returned (s.notify out method params) u next v) : Complete next := by
  unfold Server.notify at run
  split at run
  · obtain ⟨arg,_,run⟩ := Returned.before.mp run
    dsimp only at run
    split at run
    · obtain ⟨_,_,_,run⟩ := then_.mp run
      exact validated (put_ready h) run
    · cases (given.mp run).1;exact h
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact validated (put_ready h) run
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact validated (erase_ready h) run
  · exact validated (ready h _) run
  · exact validated (ready h _) run
  · cases (given.mp run).1;exact h

theorem session (h : Session out s) : Complete s := by
  induction h with
  | @start provider project =>
    constructor
    · constructor <;> simp [present,entries,fresh,contributed,distinct]
    · simp [Grounded,fresh]
  | after _ run ih => exact ih.notify run

theorem observed (h : Observed input out x) : Complete x.server := session h.session


end Broadcast

end ViveProofs.Diagnostics.Editor
