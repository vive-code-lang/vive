-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Input

namespace Vive.Compiler.Coverage.ProviderSource
open Core.Result

/-- The client, linked check and authored catalog of a successful provider binding. -/
structure Binding (s : ProviderSource) (graph : Surface.ModuleGraph) (input : FileInput) where
  front : Surface.Frontend
  client : Source.Module
  catalog : Correspondence.Catalog
  ordinary : graph.frames.isEmpty
  admitted : Surface.Frontend.admit graph (some s.catalog) = .ok front
  root : input.root = graph.modules[0]!.path
  checked : Compiler.check (client :: s.modules) s.configure = .ok input.program
  captured : Correspondence.clientCatalog s.files front input.program = .ok catalog
  retained : input.evidence = .client catalog

theorem binding {s : ProviderSource} (ok : s.bind graph = .ok input) :
    Nonempty (Binding s graph input) := by
  unfold ProviderSource.bind at ok
  by_cases ordinary : graph.frames.isEmpty
  · simp only [ordinary,↓reduceIte,pure_bind] at ok
    obtain ⟨front,admitted,ok⟩ := bind_ok ok
    split at ok
    all_goals
      obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨_,checked,ok⟩ := bind_ok ok
      obtain ⟨catalog,captured,ok⟩ := bind_ok ok
      cases ok
      exact ⟨⟨front,_,catalog,ordinary,admitted,rfl,checked,captured,rfl⟩⟩
  · simp only [if_neg ordinary] at ok
    cases ok

end Vive.Compiler.Coverage.ProviderSource
