-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Projection
import Vive.Analysis.Bounds.Graph

namespace Vive.Core.Loops.Projection

/-- The projected proof graph assigns the guard entry the local number zero. -/
private def numbered (r : Projection) := r.first :: r.ordered.toList.erase r.first
def pcs (r : Projection) := r.numbered.toArray
def position? (r : Projection) (pc : Nat) := r.numbered.idxOf? pc

theorem position_first (r : Projection) : r.position? r.first = some 0 := by
  simp [position?, numbered, List.idxOf?_cons]

theorem position_hit (r : Projection) (atPC : r.position? pc = some i) : r.pcs[i]? = some pc := by
  obtain ⟨h, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp atPC
  simpa [pcs, List.getElem?_eq_getElem h] using beq_iff_eq.mp hit

def graph (r : Projection) (source : Analysis.Bounds.Graph) : Analysis.Bounds.Graph :=
  r.pcs.map fun pc => (source[pc]?.getD []).filterMap fun (dst,effect) =>
    (r.position? dst).map (·, effect)

theorem project (r : Projection) (fromPC : r.position? pc = some i)
    (toPC : r.position? dst = some j) (step : Analysis.Bounds.Step g pc x dst y) :
    Analysis.Bounds.Step (r.graph g) i x j y := by
  obtain ⟨effect,member,taken⟩ := step
  refine ⟨effect,?_,taken⟩
  simp only [graph, Array.getElem?_map, r.position_hit fromPC]
  exact List.mem_filterMap.mpr ⟨(dst,effect),member,by simp [toPC]⟩

/-- A version's entry assumptions hold only until execution leaves that copy. -/
inductive Path (r : Projection) (g : Analysis.Bounds.Graph) (initial : System.State) :
    Nat → System.State → Prop where
  | enter : Path r g initial r.first initial
  | next : Path r g initial pc x → r.position? dst = some j →
      Analysis.Bounds.Step g pc x dst y → Path r g initial dst y

theorem Path.visit (path : Projection.Path r g initial pc x) :
    ∃ i, r.position? pc = some i ∧ Analysis.Visit (Analysis.Bounds.Step (r.graph g)) initial i x := by
  induction path with
  | enter => exact ⟨0,r.position_first,.entry⟩
  | next _ dest step ih =>
    obtain ⟨i,src,visit⟩ := ih
    exact ⟨_,dest,.next visit (r.project src dest step)⟩

end Vive.Core.Loops.Projection
