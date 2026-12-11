-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph.Data

/-! Paths and module names index a sequence of source units. These
    projections also apply to a supplied graph with no traversal. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (UnitSource)

def Access (units : Array UnitSource) (path : String) (i : Nat) :=
  ∃ u, units[i]? = some u ∧ u.path = path

def paths (units : Array UnitSource) := units.toList.map (·.path)
def names (units : Array UnitSource) := units.toList.map (·.parsed.name.text)

theorem access_push {units : Array UnitSource} : Access (units.push u) path i ↔
    (u.path = path ∧ i = units.size) ∨ Access units path i := by
  by_cases last : i = units.size <;> simp [Access,Array.getElem?_push,last]

end ViveProofs.Parser.Capture
