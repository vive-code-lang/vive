-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Branch.Progress

namespace ViveProofs.Libraries.BTree.Repack.Branch

open Resident.Stable (Indices)
variable {t : Size a (h+1) n}

theorem Progress.pop (q : Progress t s w lo top next z stop (i+1) (i+1))
    (sp : Space w a top n) (last : lo+n ≤ s.n) (low : i < t.keys) :
    Progress t s w lo top next (z.write (a+1+i) (s.slot (t.right lo i))) stop i (i+1) := by
  have narrow := t.narrow
  have parent := sp.node
  have hi := (sp.move q.size).full
  have live : t.right lo i < s.n := by have := t.endRank lo; have := t.rankOrder lo low; omega
  refine ⟨q.id_,Indices.size_write.trans q.size,q.lower,q.bound,q.aligned,?_,?_,?_,?_,?_,?_⟩
  · intro j miss
    exact (z.kept (by unfold area at miss;omega)).trans (q.outside j miss)
  · exact (z.kept (by omega)).trans q.header
  · intro j inside
    exact (z.kept (by omega)).trans (q.edge j inside)
  · intro j before
    refine (q.waiting j (by omega)).move Indices.size_write ?_
    intro k hit
    exact z.kept (by unfold address at hit;omega)
  · intro j after end_
    by_cases here : i=j
    · subst j; exact z.at_write (by omega) (s.slot_fit live)
    exact (z.kept (by omega)).trans (q.key j (by omega) end_)
  intro j after end_
  refine (q.kids _ after end_).move Indices.size_write (Nat.le_refl stop) ?_
  intro k slot
  exact z.kept (by unfold area address at slot;omega)

end ViveProofs.Libraries.BTree.Repack.Branch
