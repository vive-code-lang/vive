-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Hosted
import Vive.Analysis.Reachable

namespace Vive.Core.Reference.Interleaving.Hosted
open FrameOccupancy

/-- Only the entry task can unwind. Each worker's entire call graph,
    including any further launches, has ordinary exits. -/
structure Unwind (source : Program) (p : Checked) (name : String)
    extends Certificate source p name true where
  workers : List String
  checked : Control p workers
  arms : ∀ {q pc gate}, Registered p frame.names q → Parallel.site q pc = .ok gate →
    gate.left.name ∈ workers ∧ gate.right.name ∈ workers

private def roots (p : Checked) (names : List String) : List String :=
  names.flatMap fun name => (p.findProc? name).elim [] fun (q : CheckedProc) =>
    (List.range q.code.size).flatMap fun (pc : Nat) => match q.code[pc]? with
      | some (.step .joinStart ..) => (Parallel.site q pc).toOption.elim [] fun gate => [gate.left.name,gate.right.name]
      | _ => []

private theorem workersAt (body : Registered p names q) (site : Parallel.site q pc = .ok gate) :
    gate.left.name ∈ roots p names ∧ gate.right.name ∈ roots p names := by
  obtain ⟨name,member,resolved⟩ := body
  obtain ⟨_,start,_⟩ := ParallelReturn.site_calls _ _ _ site
  have valid := (Array.getElem?_eq_some_iff.mp start).1
  have arm {w} (worker : w ∈ [gate.left.name,gate.right.name]) : w ∈ roots p names := by
    apply List.mem_flatMap.mpr
    refine ⟨name,member,?_⟩
    simp only [resolved,Option.elim_some]
    refine List.mem_flatMap.mpr ⟨pc,List.mem_range.mpr valid,?_⟩
    simpa only [start,site,Except.toOption,Option.elim_some] using worker
  exact ⟨arm (by simp),arm (by simp)⟩

private def children (p : Checked) (name : String) : Result (List String) := do
  let some q := p.findProc? name | throw s!"missing worker '{name}'"
  return q.code.toList.filterMap fun
    | .step (.call child ..) .. => some child
    | _ => none

def unwind (frame : Composition.Certificate source p name true) : Except Failure (Unwind source p name) := do
  let root ← check frame true
  match done : Analysis.Reachable.reachableFromRoots (roots p root.frame.names) (children p) with
  | .error reason => throw ⟨name,none,reason⟩
  | .ok workers =>
    let valid ← controlFor p name workers false
    have all {w} (seed : w ∈ roots p root.frame.names) : w ∈ workers :=
      ((Analysis.Reachable.reachableFromRoots_exact done).2.1 w).mpr (.root seed)
    return { toCertificate := root, workers, checked := valid.down,
             arms := fun body site => ⟨all (workersAt body site).1,all (workersAt body site).2⟩ }

end Vive.Core.Reference.Interleaving.Hosted
