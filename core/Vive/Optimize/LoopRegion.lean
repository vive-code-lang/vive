import Vive.Optimize.Bounds

namespace Vive.Optimize.LoopVersion

open System

/-- The specialized blocks use local solver indices and retain their source
    PC in the renderer. An edge leaving this interval ends the current visit. -/
structure Region where
  first : Nat
  size : Nat

def Region.In (r : Region) (pc : Nat) := r.first ≤ pc ∧ pc < r.first + r.size

def Region.contains (r : Region) (pc : Nat) : Bool := decide (r.first ≤ pc ∧ pc < r.first + r.size)

/-- An outside edge into the header can run an entry gate. Internal hot
    backedges stay in the same copy, and every other external edge stays raw. -/
def Region.target (r : Region) (header size : Nat) (gate hot : Bool) (pc dst : Nat) :=
  let space := if hot then (if dst == header || r.contains dst then 1 else 0)
               else if dst == header && pc != header && !r.contains pc then (if gate then 2 else 1) else 0
  space * size + dst

theorem Region.target_source (r : Region) {size : Nat} (present : dst < size) :
    r.target header size gate hot pc dst % size = dst := by
  unfold target
  simp [Nat.add_mod, Nat.mod_eq_of_lt present]

theorem Region.gate_on_entry (r : Region) {size : Nat} (outside : r.contains pc = false) (other : pc ≠ header) :
    r.target header size true false pc header = 2 * size + header := by simp [target, outside, other]

theorem Region.raw_nonheader (r : Region) {size : Nat} (other : dst ≠ header) :
    r.target header size gate false pc dst = dst := by simp [target, other]

theorem Region.hot_backedge (r : Region) {size : Nat} :
    r.target header size gate true pc header = size + header := by simp [target]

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

end Vive.Optimize.LoopVersion
