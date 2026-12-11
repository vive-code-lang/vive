-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import ViveProofs.Diagnostics.Editor.Lexical.Loaded
import ViveProofs.Effects.Link.Claims

/-! The file loader supplies parsed module documents to the checked frontend. -/
namespace ViveProofs.Diagnostics.Editor.Navigation

open Vive.Surface (ModuleGraph Frontend)

theorem documents (load_ : Returned (ModuleGraph.load path original tab standalone saved) u graph v) :
    Effects.Link.Documents graph := by
  obtain ⟨h⟩ := Lexical.loaded load_
  refine ⟨h.closure.names,?_⟩
  intro u hit
  obtain ⟨i⟩ := h.closure.sources u hit
  exact ⟨_,ViveProofs.Parser.Modules.readGraphUnit_iff.mp i.parsed⟩

theorem of_graph (run : Returned (Vive.Surface.Program.ofGraph g opts session) u prog v) :
    ∃ catalog, Frontend.admit g catalog opts.toOptions = .ok prog.toFrontend := by
  unfold Vive.Surface.Program.ofGraph at run
  obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
  dsimp only at run
  split at run <;> obtain ⟨cat,_,_,run⟩ := Returned.then_.mp run
  all_goals
    obtain ⟨f,ok,run⟩ := Returned.before.mp run
    obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
    split at run
    · cases (Returned.given.mp run).1
      exact ⟨cat,ok⟩
    · obtain ⟨_,bad,_⟩ := Returned.before.mp run
      cases bad

end ViveProofs.Diagnostics.Editor.Navigation
