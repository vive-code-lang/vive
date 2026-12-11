-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Projection
import Vive.Core.KeyLower.Reuse
import Vive.Compiler.Check

/-! The selected workers retain a common checked unit for their
    grant obligations, including through concrete rechecking. -/
namespace ViveProofs.Typing.Producer
open Vive.Core

theorem modules_grants (loaded : Vive.Compiler.check modules configure = .ok graph) : Capabilities.Source graph := by
  obtain ⟨_,_,loaded⟩ := Result.bind_ok loaded
  obtain ⟨_,_,accepted⟩ := Result.bind_ok loaded
  exact Capabilities.Source.admitted accepted

theorem files_grants (loaded : Vive.Compiler.fromFiles files configure = .ok graph) : Capabilities.Source graph := by
  obtain ⟨_,_,loaded⟩ := Result.bind_ok loaded
  exact modules_grants loaded

theorem lower_grants (loaded : lowerKeys p root = .ok graph) : Capabilities.Source graph := by
  obtain ⟨_,_,_,_,_,accepted,keep⟩ := KeyLower.lowerKeys_build loaded
  exact Capabilities.Source.pruned accepted keep

theorem specialized_grants (origin : Capabilities.Source p) (selected : p.specializeRoots roots = .ok (graph,names)) :
    Capabilities.Source graph := by
  cases roots
  · cases selected
    exact origin.selected (by simp)
  obtain ⟨_,_,selected⟩ := Result.bind_ok selected
  obtain ⟨_,_,selected⟩ := Result.bind_ok selected
  obtain ⟨_,used,selected⟩ := Result.bind_ok selected
  split at selected
  · cases selected
    exact origin.selected (fun _ h => ((KeyLower.sourceGraph_workers used).2.2 _ h).1)
  rcases KeyLower.lowerInstances_build selected with ⟨bad,_⟩ | ⟨_,_,_,_,accepted,pruned⟩
  · contradiction
  exact Capabilities.Source.pruned accepted pruned

end ViveProofs.Typing.Producer
