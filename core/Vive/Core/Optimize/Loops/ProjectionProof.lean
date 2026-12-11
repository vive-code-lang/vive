-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Projection
import Vive.Analysis.Bounds.Graph

namespace Vive.Core.Loops

def Projection.graph (r : Projection) (source : Analysis.Bounds.Graph) : Analysis.Bounds.Graph :=
  r.pcs.map fun pc => (source[pc]?.getD []).filterMap fun (dst,effect) =>
    (r.position? dst).map (·, effect)

theorem Projection.project (r : Projection) (fromPC : r.position? pc = some i)
    (toPC : r.position? dst = some j) (step : Analysis.Bounds.Step g pc x dst y) :
    Analysis.Bounds.Step (r.graph g) i x j y := by
  obtain ⟨effect,member,taken⟩ := step
  refine ⟨effect,?_,taken⟩
  have original := r.position_hit fromPC
  simpa [Projection.graph, Array.getElem?_map, original] using
    (List.mem_filterMap.mpr ⟨(dst,effect),member,by simp [toPC]⟩ :
      (j,effect) ∈ (g[pc]?.getD []).filterMap (fun (d,e) => (r.position? d).map (·,e)))

/-- A version's entry assumptions hold only until execution leaves that copy. -/
inductive Projection.Path (r : Projection) (g : Analysis.Bounds.Graph) (initial : System.State) :
    Nat → System.State → Prop where
  | enter : Path r g initial r.first initial
  | next : Path r g initial pc x → r.position? dst = some j →
      Analysis.Bounds.Step g pc x dst y → Path r g initial dst y

theorem Projection.Path.visit (path : Projection.Path r g initial pc x) :
    ∃ i, r.position? pc = some i ∧ Analysis.Visit (Analysis.Bounds.Step (r.graph g)) initial i x := by
  induction path with
  | enter => exact ⟨0,r.position_first,.entry⟩
  | next _ dest step ih =>
    obtain ⟨i,src,visit⟩ := ih
    exact ⟨_,dest,.next visit (r.project src dest step)⟩

end Vive.Core.Loops
