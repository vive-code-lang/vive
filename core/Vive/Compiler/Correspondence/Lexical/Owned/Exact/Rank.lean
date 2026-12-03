-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Quiet

/-! A rank proposal is checked against every silent edge of the
physical worker. Locations with a separate progress proof can be
treated as terminal when checking the rank. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core

structure Rank (g : Checked) (q : CheckedProc) (covered : List Nat := []) where
  level : Nat → Nat
  descends : ∀ {pc : Nat} {instr}, pc ∉ covered → q.code[pc]? = some instr →
    ∀ next ∈ edges g q pc instr, level next < level pc

theorem Rank.settled (r : Rank g q ps) (known : Covered g q ps) (pc : Nat) : Settled g q pc := by
  by_cases closed : pc ∈ ps
  · exact known _ closed
  · apply Settled.successors
    intro ins site i member
    exact r.settled known i
termination_by r.level pc
decreasing_by exact r.descends closed site i member

private def visit (next : Array (List Nat)) : Nat → Array Nat → Nat → Array Nat
  | 0, rs, _ => rs
  | fuel+1, rs, i =>
    if rs[i]?.getD 1 != 0 then rs
    else
      let steps := next[i]!
      let ranks := steps.foldl (visit next fuel) (rs.set! i 1)
      let level := steps.foldl (fun best j => max best (ranks[j]?.getD 0)) 0
      ranks.set! i (level+1)

def rank (g : Checked) (q : CheckedProc) (covered : List Nat := []) : Result (Rank g q covered) :=
  let count := q.code.size
  let indices := List.range count
  let next := (Array.range count).map fun i => if i ∈ covered then [] else edges g q i q.code[i]!
  let levels := indices.foldl (visit next count) (Array.replicate count 0)
  let level := fun i : Nat => levels[i]?.getD 0
  if checked : indices.all (fun i => next[i]!.all (fun j => level j < level i)) then
    .ok ⟨level,by
      intro pc instr outside hit dst listed
      obtain ⟨inside,get⟩ := Array.getElem?_eq_some_iff.mp hit
      have seen := List.all_eq_true.mp checked pc (List.mem_range.mpr inside)
      have row : next[pc]! = edges g q pc instr := by
        rw [getElem!_pos next pc (by simp [next,count,inside])]
        simp [next,get,outside,getElem!_pos q.code pc inside]
      change next[pc]!.all _ = true at seen
      rw [row] at seen
      exact of_decide_eq_true (List.all_eq_true.mp seen _ listed)⟩
  else .error "potential silent cycle before the next lexical action"

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
