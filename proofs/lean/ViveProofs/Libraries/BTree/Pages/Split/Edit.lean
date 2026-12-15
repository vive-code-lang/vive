-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Code

namespace ViveProofs.Libraries.BTree.Pages.Split

open Resident.Stable (Indices)
variable {w v t u : Indices} {x : Site}

theorem Room.point (h : Room w x) : x.parent ≤ x.point ∧ x.point ≤ x.parent+8 := by
  have := h.low
  have := h.bound
  unfold Site.point
  omega

theorem copyEdit (h : Room w x) (cp : sliced x w v) : Changed w v [x.right] := by
  have start := (New.reset h.right).1
  exact start.trans (.move cp (h.right.moved start.toSame) (by simp) (by omega) (by omega) (by split <;> omega))

theorem shiftEdit (h : Room w x) (prev : w.Same v) (gap : shifted x w v t) : Changed v t [x.parent] := by
  have := h.low
  have := h.bound
  exact .move gap (h.root.moved prev) (by simp)
    (by unfold Site.point;omega) (by unfold Site.point;omega) (by unfold Site.point;omega)

theorem both (h : Room w x) (cp : sliced x w v) (gap : shifted x w v t) : Changed w t [x.parent,x.right] := by
  have e := copyEdit h cp
  exact (e.enlarge (by simp)).trans ((shiftEdit h e.toSame gap).enlarge (by simp))

theorem promoteEdit (h : Room w x) (prev : w.Same t) : Changed t (promote x w t) [x.parent] := by
  have := h.point
  have here := h.root.moved prev
  have a : Changed t (t.write (x.point+1) (w.map (x.left+5))) [x.parent] :=
    .write here (by simp) (by omega) (by omega)
  exact a.trans (.write (here.moved a.toSame) (by simp) (by omega) (by omega))

theorem footprint (h : Room w x) (done : result x w u) : Changed w u x.addresses := by
  obtain ⟨v,t,cp,gap,rfl⟩ := done
  have first := both h cp gap
  have moved := promoteEdit h first.toSame
  let q := promote x w t
  have a : Changed w q x.addresses :=
    (first.enlarge (by simp [Site.addresses])).trans (moved.enlarge (by simp [Site.addresses]))
  have b : Changed w (q.write x.left 4) x.addresses :=
    a.trans (.write (h.left.moved a.toSame) (by simp [Site.addresses]) (by omega) (by omega))
  have c : Changed w ((q.write x.left 4).write x.right 4) x.addresses :=
    b.trans (.write (h.right.moved b.toSame) (by simp [Site.addresses]) (by omega) (by omega))
  exact c.trans (.write (h.root.moved c.toSame) (by simp [Site.addresses]) (by omega) (by omega))

end ViveProofs.Libraries.BTree.Pages.Split
