import Vive.ControlFlow

namespace Vive.ControlFlow

/-- Put a copy of the loop body immediately before its header. Alternate
    entries run that copy until they join the ordinary loop or leave it. -/
structure LoopEntry where
  header : Nat
  stop : Nat

namespace LoopEntry

def copies (s : LoopEntry) := s.stop - (s.header + 1)

def original (s : LoopEntry) (pc : Nat) :=
  if pc < s.header then pc else pc + s.copies

def copied (s : LoopEntry) (pc : Nat) :=
  s.header ≤ pc && pc < s.header + s.copies

def source (s : LoopEntry) (pc : Nat) :=
  if pc < s.header then pc else if pc < s.header + s.copies then pc + 1 else pc - s.copies

/-- An edge entering the middle from outside the original loop goes to the
    copy. The copy's own forward edges also stay there until it reaches the
    header or an exit. The copied source block `dst` occupies position `dst-1`. -/
def target (s : LoopEntry) (pc dst : Nat) :=
  if s.header < dst ∧ dst < s.stop ∧ (pc < s.header + s.copies ∨ s.stop + s.copies ≤ pc)
    then dst - 1 else s.original dst

@[simp] theorem source_original (s : LoopEntry) (pc : Nat) : s.source (s.original pc) = pc := by
  by_cases before : pc < s.header
  · simp [source,original,before]
  · have later : ¬ pc + s.copies < s.header := by omega
    have after : ¬ pc + s.copies < s.header + s.copies := by omega
    simp [source,original,before,later,after]

@[simp] theorem source_target (s : LoopEntry) (pc dst : Nat) : s.source (s.target pc dst) = dst := by
  unfold target
  split
  · rename_i h
    have start : ¬ dst - 1 < s.header := by omega
    have endPos : dst - 1 < s.header + s.copies := by unfold copies; omega
    rw [source,if_neg start,if_pos endPos]
    omega
  · exact s.source_original dst

/-- The edge renderer uses the position of the selected copy of the instruction. -/
theorem rendered_at (s : LoopEntry) (pc : Nat) :
    (if s.copied pc then s.source pc - 1 else s.original (s.source pc)) = pc := by
  by_cases before : pc < s.header
  · have early : ¬ s.header ≤ pc := by omega
    simp [copied,source,original,before,early]
  · have after : s.header ≤ pc := by omega
    by_cases middle : pc < s.header + s.copies
    · simp [copied,source,before,after,middle]
    · have originalPC : ¬ pc - s.copies < s.header := by omega
      simp [copied,source,original,before,middle,originalPC]
      omega

theorem size_bound (s : LoopEntry) (within : s.stop ≤ n) : n + s.copies ≤ 2*n := by
  unfold copies
  omega

def successors (s : LoopEntry) (edges : Array (List Nat)) (pc : Nat) :=
  edges[s.source pc]!.map (s.target pc)

def graph (s : LoopEntry) (edges : Array (List Nat)) :=
  Array.ofFn fun (pc : Fin (edges.size + s.copies)) => s.successors edges pc

/-- Projection preserves the entire ordered successor list, including two
    distinct outcomes that happen to reach the same instruction. -/
theorem project_successors (s : LoopEntry) (edges : Array (List Nat)) (pc : Nat) :
    (s.successors edges pc).map s.source = edges[s.source pc]! := by
  simp [successors,List.map_map,Function.comp_def]

theorem graph_successors (s : LoopEntry) (edges : Array (List Nat)) (i : Fin (edges.size + s.copies)) :
    (s.graph edges)[i.val]? = some (s.successors edges i) := by
  simp [graph]

/-- Find a loop with a side entry in source order. Entry zero is kept at zero,
    and at most one copy of each original block can appear in the result. -/
def find? (edges : Array (List Nat)) (live : Array Bool) : Option LoopEntry := Id.run do
  let stops := loopEnds edges live
  for header in [1:edges.size] do
    let stop := stops[header]!
    if header+1 < stop then
      for h : src in [:edges.size] do
        if live[src]! && (src < header || stop ≤ src) && edges[src].any (fun dst => header < dst && dst < stop) then
          return some ⟨header,stop⟩
  return none

end LoopEntry
end Vive.ControlFlow
