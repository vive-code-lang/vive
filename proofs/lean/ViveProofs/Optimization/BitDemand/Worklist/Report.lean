-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Windows
import ViveProofs.Optimization.BitDemand.Worklist.Uses

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache contextOf)
open Vive.Core.BitDemand (Demand Inputs Exits Observation observe analyze inputBits proposal)

def report (c : Context) (ins : Inputs) (d : Demand) (s : Cache) (wide : Bool) : Observation :=
  { plan := if wide then (Vive.Core.BitDemand.projection c d s).1 else {}
    arguments := c.p.decl.args.toArray.mapIdx (inputBits c.p d)
    calls := (c.p.graph.sites.toList.filterMap (proposal ins d)).toArray }

abbrev answer (c : Context) (ins : Inputs) (exits : Exits) := Vive.Core.BitDemand.solve c ins exits {}
def proposed (c : Context) (ins : Inputs) (exits : Exits) :=
  let out := answer c ins exits
  (Vive.Core.BitDemand.projection c out.1 out.2).1

/-- Calls are reported in site order. A known direct call publishes
the demand for its own argument on each continuation independently. -/
theorem observe_eq (p : CheckedProc) (fs : Array (Option UInt64)) (ins : Inputs) (exits : Exits) (wide : Bool) :
    let c := contextOf p fs
    let out := answer c ins exits
    observe p fs ins exits wide = report c ins out.1 out.2 wide := by
  simp only [observe,report,←Array.toList_filterMap,Array.toArray_toList]
  rfl

theorem observation (p fs ins exits wide) :
    (observe p fs ins exits wide).plan = if wide then proposed (contextOf p fs) ins exits else {} := by
  rw [observe_eq]; rfl

theorem analyze_eq (p fs) : analyze p fs =
    if Vive.Core.BitDemand.hasWide p then proposed (contextOf p fs) {} (fun _ _ => all) else {} := rfl

theorem projected (c : Context) (ins : Inputs) (exits : Exits) : Projected c (answer c ins exits).1 (proposed c ins exits) :=
  projection c _ _

end ViveProofs.Optimization.BitDemand.Worklist
