-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.CheckedProc

/-- Name-only graphs may omit empty rows. Compare the registered orders
    explicitly if either graph contains a nondefault site. -/
def priorityRows (p : CheckedProc) : Array (List (List Nat)) :=
  if p.decl.body.all (fun ln => ln.priorities.isEmpty) then #[] else p.decl.body.map Line.priorities

theorem priorityAt_table (p : CheckedProc) (pc : Nat) :
    p.priorityGroupsAt pc = p.priorityRows[pc]?.getD [] := by
  unfold priorityGroupsAt priorityRows
  split
  · rename_i empty
    cases he : p.decl.body[pc]? with
    | none => simp
    | some line =>
      obtain ⟨inBounds,eq⟩ := Array.getElem?_eq_some_iff.mp he
      have e := Array.all_eq_true.mp empty pc inBounds
      simp_all
  · simp

theorem samePriority {a b : CheckedProc} (eq : a.priorityRows = b.priorityRows) (pc : Nat) :
    a.prioritiesAt pc = b.prioritiesAt pc := by
  rw [prioritiesAt,prioritiesAt,priorityAt_table,priorityAt_table,eq]

end Vive.Core.CheckedProc
