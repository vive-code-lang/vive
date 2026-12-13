-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Files

/-! Every returned module and the bindings saved with it come from
    the same successful load. Admission checks that ordered module list. -/
namespace ViveProofs.Packages.Loader
open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)

theorem retained (run : Returned (LoadedSources.admit loaded r deps old) u a v) :
    a.modules = loaded.modules ∧ a.sources = loaded.prepared ∧ a.paths = loaded.paths := by
  cases loaded
  dsimp only [LoadedSources.admit] at run
  obtain ⟨_,_,run⟩ := Returned.before.mp run
  repeat' first
    | (cases (Returned.given.mp run).1; exact ⟨rfl,rfl,rfl⟩)
    | obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
    | split at run

theorem loaded (run : Returned (admitSources r deps old overlay) u a v) :
    ∃ state, Nonempty (Capture r deps overlay false u state) ∧
      a.modules = state.modules ∧ a.sources = state.prepared ∧ a.paths = state.paths := by
  unfold admitSources at run
  obtain ⟨state,_,read,pass⟩ := Returned.then_.mp run
  exact ⟨state,acquired read,retained pass⟩

theorem admitted_module (run : Returned (admitSources r deps old overlay) u a v) (mem : unit ∈ a.modules) :
    ∃ state, ∃ c : Capture r deps overlay false u state, ∃ path text original,
      (path,text) ∈ state.files.texts ∧
      state.files.moduleAt path text (some (sourceOrigin c.inputs)) = .ok original ∧
      unit = moduleLabels c.inputs path original ∧ unit.file = original.file := by
  obtain ⟨state,⟨c⟩,same,_⟩ := loaded run
  exact ⟨state,c,source_module (bound c.bound).2.1 (same ▸ mem)⟩

end ViveProofs.Packages.Loader
