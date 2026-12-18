-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Reachable
import Vive.Analysis.Reachable.IndexedExact

namespace ViveProofs.Imports
open Vive.Source (reachableFiles)
open Vive.Source.Reachable (Imports Paths)
open Vive.Analysis.Reachable (Path visit_exact)

theorem reachable_iff (deps : Imports) (file origin : String) :
    origin ∈ reachableFiles deps file ↔ Path deps (· = file) origin := by
  simpa [reachableFiles,Vive.Source.Reachable.visit,Std.HashSet.mem_iff_contains] using visit_exact deps [file] origin

/-- A lookup can answer local and direct imports without walking the graph. -/
theorem imports_reachable (deps : Imports) (file origin : String) :
    (Vive.Source.importsFor deps file).contains origin = (reachableFiles deps file).contains origin := by
  simp only [Vive.Source.ImportPaths.contains,Vive.Source.importsFor,Thunk.get,Std.HashSet.contains_ofList]
  cases direct : (file :: deps.getD file []).contains origin with
  | false => simp
  | true =>
    have path : Path deps (· = file) origin := by
      rcases List.mem_cons.mp (List.contains_iff_mem.mp direct) with rfl | edge
      · exact .start rfl
      · exact .follow (.start rfl) edge
    simp only [Std.HashSet.mem_iff_contains.mp ((reachable_iff deps file origin).mpr path),Bool.true_or]

end ViveProofs.Imports
