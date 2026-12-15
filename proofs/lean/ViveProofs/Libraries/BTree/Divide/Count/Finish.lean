-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Model

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

private theorem report (g : Layout p q v.projection) (live : v.n≠0) :
    Runs p pol q m x 52 (fun s => (input x s).set 28 (reg x.place)) := by
  have within := x.cut.1
  have low := Nat.lt_of_le_of_lt within v.fit
  have up : v.n-x.place < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.fit
  have eq : high x = decide (v.n-x.place<x.place) := by simp [high,live]
  intro s
  refine At.bin (g.body.site 52) (IndexedSort.subtract within) rfl ?_
  refine Resident.selectMin (g.body.site 53) up low rfl rfl ?_
  refine lt (g.body.site 54) up low rfl rfl ?_
  rw [←eq]
  refine At.set (g.body.site 55) (smaller x).toUInt64 rfl ?_
  refine At.set (g.body.site 56) (high x).toNat.toUInt64 rfl ?_
  exact At.finish (g.body.site 57) (result x) rfl ⟨rfl,rfl,rfl⟩

/-- The selected side to count need not have been the smaller
    one. Compute the two exact lengths and choose only now. -/
theorem finish (g : Layout p q v.projection) (live : v.n≠0) (side : Bool) :
    Runs p pol q m x 48 (tally x (portion x side) side) := by
  have within := x.cut.1
  intro frame
  cases side
  · refine At.test (g.body.site 48) true rfl ?_
    refine At.set (g.body.site 51) x.place.toUInt64 rfl ?_
    exact At.rebase (report g live) rfl
  refine At.test (g.body.site 48) false rfl ?_
  refine At.bin (g.body.site 49) (IndexedSort.subtract (Nat.sub_le v.n x.place)) rfl ?_
  rw [show v.n-(v.n-x.place)=x.place by omega]
  refine At.jump (g.body.site 50) ?_
  exact At.rebase (report g live) rfl

end ViveProofs.Libraries.BTree.Divide.Count
