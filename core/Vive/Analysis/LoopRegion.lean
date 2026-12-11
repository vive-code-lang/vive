import Vive.Analysis.LoopGuard
import Vive.Analysis.Bounds.Graph

namespace Vive.Analysis.LoopVersion

open System

/-- The specialized blocks use local solver indices and retain their source
    PC in the renderer. An edge leaving this interval ends the current visit. -/
structure Region where
  first : Nat
  size : Nat

def Region.In (r : Region) (pc : Nat) := r.first ≤ pc ∧ pc < r.first + r.size

def Region.contains (r : Region) (pc : Nat) : Bool := decide (r.first ≤ pc ∧ pc < r.first + r.size)

def Region.target (r : Region) := LoopVersion.target r.contains

def Region.graph (r : Region) (original : Bounds.Graph) : Bounds.Graph :=
  Array.ofFn (n := r.size) fun i => (original[r.first + i.val]?.getD []).filterMap fun (dst,e) =>
    if r.contains dst then some (dst - r.first, e) else none

private theorem project {r : Region} (source : r.In pc) (dest : r.In dst) (step : Bounds.Step g pc x dst y) :
    Bounds.Step (r.graph g) (pc-r.first) x (dst-r.first) y := by
  obtain ⟨effect,mem,taken⟩ := step
  obtain ⟨lo,hi⟩ := source
  have pos : pc - r.first < r.size := by omega
  have same : r.first + (pc-r.first) = pc := by omega
  refine ⟨effect,?_,taken⟩
  simp only [Region.graph, Array.getElem?_ofFn, dif_pos pos, same, Option.getD_some]
  exact List.mem_filterMap.mpr ⟨(dst,effect),mem,by simp [Region.contains, show r.first ≤ dst ∧ dst < r.first + r.size from dest]⟩

/-- A traversal begins at the region's first block and ends when control
    leaves it. A region containing its header may cover many iterations. -/
inductive Path (r : Region) (g : Bounds.Graph) (initial : State) : Nat → State → Prop where
  | enter (nonempty : 0 < r.size) : Path r g initial r.first initial
  | next : Path r g initial pc x → r.In dst → Bounds.Step g pc x dst y → Path r g initial dst y

theorem Path.localVisit {initial : State} (path : Path r g initial pc x) :
    r.In pc ∧ Visit (Bounds.Step (r.graph g)) initial (pc-r.first) x := by
  induction path with
  | enter nonempty => exact ⟨⟨Nat.le_refl _, by omega⟩, by simpa using (Visit.entry (step := Bounds.Step (r.graph g)) (initial := initial))⟩
  | next _ dest step ih => exact ⟨dest, .next ih.2 (project ih.1 dest step)⟩

end Vive.Analysis.LoopVersion
