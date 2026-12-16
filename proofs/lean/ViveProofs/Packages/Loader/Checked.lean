-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Files

/-! Every returned module and the bindings saved with it come from
    the same successful load. Admission checks that ordered module list. -/
namespace ViveProofs.Packages.Loader
open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)

/-- The returned bindings come from the same load. Additional reads come
    only from the pinned contract and its successful dispatch review. -/
def Reviewed (r : SourceRequest) (deps : List Vive.Compiler.Package.Unit)
    (before : Vive.Surface.Package.Prepared) (a : Admitted) :=
  match r.contract with
  | none => a.sources = before
  | some file => ∃ u expected v reads,
    Returned (Vive.JsonInput.readFile (System.FilePath.mk r.directory / file)) u expected v ∧
    contractReads r before a.product deps expected = Except.ok reads ∧
    a.sources = {before with uses := reads ++ before.uses}

theorem retained (run : Returned (LoadedSources.admit loaded r deps old) u a v) :
    a.modules = loaded.modules ∧ Reviewed r deps loaded.prepared a ∧ a.paths = loaded.paths := by
  cases loaded
  dsimp only [LoadedSources.admit] at run
  obtain ⟨⟨result,children⟩,_,run⟩ := Returned.before.mp run
  cases pin : r.contract <;> simp only [pin,Reviewed] at run ⊢
  · cases (Returned.given.mp run).1
    exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨expected,_,read,run⟩ := Returned.then_.mp run
    obtain ⟨reads,checked,run⟩ := Returned.before.mp run
    cases (Returned.given.mp run).1
    exact ⟨rfl,⟨_,_,_,reads,read,Vive.Core.Result.of_mapError checked,rfl⟩,rfl⟩

theorem loaded (run : Returned (admitSources r deps old overlay) u a v) :
    ∃ state, Nonempty (Capture r deps overlay false u state) ∧
      a.modules = state.modules ∧ Reviewed r deps state.prepared a ∧ a.paths = state.paths := by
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
