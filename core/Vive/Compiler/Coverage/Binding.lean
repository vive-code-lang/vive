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
  obtain ⟨linked,_,ok⟩ := bind_ok ok
  obtain ⟨catalog,captured,ok⟩ := bind_ok ok
  obtain ⟨client,checked⟩ := linked.checked
  cases ok
  exact ⟨⟨linked.front,client,catalog,linked.ordinary,linked.admitted,rfl,checked,captured,rfl⟩⟩

end Vive.Compiler.Coverage.ProviderSource
