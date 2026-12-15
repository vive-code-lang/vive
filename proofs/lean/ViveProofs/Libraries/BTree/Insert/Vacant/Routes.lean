-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Vacant.Code

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

theorem direct (g : Layout p q v.projection) (ticket : Ticket x a i)
    (on : a≠0) (room : v.n<v.cells.size) (small : v.nodes.map a<9) :
    Runs p pol q m 13 (opened x a i val) (post x i val pol m) := by
  have hit := ticket.direct (pol:=pol) (m:=m) on room small
  have plan := Leaf.plan g.search.search.pick ticket.ready hit
  obtain ⟨_,_,_,_,ran,u,rfl,rfl,rfl,done⟩ := Leaf.worker (pol:=pol) (m:=m) (val:=val) g.leaf plan
  intro frame
  refine At.call g.add (g.body.site 13) (added u) ran rfl (restore_three rfl) ?_
  refine At.jump (g.body.site 14) ?_
  exact At.finish (g.body.site 16) (output true u i x.needle val) rfl ⟨u,rfl,.added hit done⟩

theorem retry (g : Layout p q v.projection) (ticket : Ticket x a i) :
    Runs p pol q m 15 (opened x a i val) (post x i val pol m) := by
  obtain ⟨_,_,_,after,ran,u,status,rfl,rfl,done⟩ := Map.strict (pol:=pol) (m:=m) g.search x val ticket.ready
  intro frame
  cases status with
  | duplicate =>
    obtain ⟨_,yes⟩ := done.resident
    rw [ticket.absent] at yes
    cases yes
  | added =>
    refine At.call g.retry (g.body.site 15) (added u) ran rfl (restore_three rfl) ?_
    exact At.finish (g.body.site 16) (output true u i x.needle val) rfl ⟨u,rfl,done⟩
  | denied =>
    refine At.call g.retry (g.body.site 15) (·.set 2 (some u.object)) ran rfl (restore_set rfl) ?_
    refine At.set (g.body.site 17) 0 rfl ?_
    refine Records.pack (g.body.site 18) [u.object,.word 0,.word i.toUInt64,x.needle] rfl ?_
    exact At.finish (g.body.site 19) (output false u i x.needle val) rfl ⟨u,rfl,done⟩

end ViveProofs.Libraries.BTree.Insert.Vacant
