-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Analysis.Postorder.Cycles

namespace Vive.Core.Loops

/-- In an exact lap every internal edge except a backedge strictly decreases
    position in an ordering of the whole region. Both outcomes are included. -/
theorem exactLaps_ordered {p : CheckedProc} {r : Region} {test : Nat}
    (accepted : exactLaps p r test = true) :
    ∃ order : List Nat, order.length = r.size ∧ r.members.toList ⊆ order ∧
      ∀ pc ∈ order, ∀ dst ∈ Instr.successors p.code[pc]!, dst ≠ r.header → r.contains dst →
        dst ∈ order ∧ order.idxOf dst < order.idxOf pc := by
  unfold exactLaps at accepted
  replace accepted := (Bool.and_eq_true_iff.mp accepted).2
  split at accepted
  next order scanned =>
    obtain ⟨_,inventory,closed⟩ := Analysis.Postorder.inventory scanned
    have ordered := (Analysis.Postorder.ordered_iff scanned).mpr rfl
    refine ⟨order, eq_of_beq accepted, fun pc h => (inventory pc).2 (.root h), ?_⟩
    intro pc h dst edge forward inside
    apply ordered.descends closed h
    exact .edge ⟨_,rfl,List.mem_filter.mpr ⟨edge,by simp [forward,inside]⟩⟩
  next => cases accepted

end Vive.Core.Loops
