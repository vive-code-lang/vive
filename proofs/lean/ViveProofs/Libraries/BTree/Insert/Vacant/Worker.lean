-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Vacant.Routes

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

theorem worker (g : Layout p q v.projection) (ticket : Ticket x a i) (val : Value) :
    Produces p pol (Machine.frame q (input x a i val)) m (post x i val pol m) := by
  have fit : a<UInt64.size := by
    rcases ticket.where_ with rfl|⟨site,_⟩
    · decide
    have := site.size;have := v.words;omega
  let s := (Bank.empty.set 0 (some (Entry.Ticket.vacant x a i))).set 1 (some val)
  have slower := retry (pol:=pol) (m:=m) (val:=val) g ticket
  refine Produces.start g.body (n:=12) (s:=s) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object,.word a.toUInt64,.word i.toUInt64,x.needle] rfl ?_
  refine testZero (g.body.site 1) fit rfl (fun _ => At.rebase slower rfl) ?_
  intro active
  refine At.borrow (g.body.site 2) v.entries rfl ?_
  refine At.write (g.body.site 3) 6 v.n.toUInt64 rfl ?_
  refine Into.dispose (g.body.site 4) (.reference v.entries) rfl ?_
  rw [release]
  refine At.borrow (g.body.site 5) v.entries rfl ?_
  refine At.write (g.body.site 6) 8 v.cells.size.toUInt64 rfl ?_
  refine Into.dispose (g.body.site 7) (.reference v.entries) rfl ?_
  rw [release]
  refine At.lt (g.body.site 8) v.fit v.width rfl rfl ?_ (fun _ => At.rebase slower rfl)
  intro room
  have := (ticket.where_.resolve_left active).1.size
  refine At.borrow (g.body.site 9) v.table rfl ?_
  refine v.load (g.body.site 10) (i:=a) (by omega) rfl rfl rfl ?_
  refine Into.dispose (g.body.site 11) (.reference v.table) rfl ?_
  rw [release]
  refine At.lt (g.body.site 12) (v.nodes.sized a) (show 9<UInt64.size by decide) rfl rfl ?_
    (fun _ => At.rebase slower rfl)
  intro small
  exact At.rebase (direct g ticket active room small) rfl

end ViveProofs.Libraries.BTree.Insert.Vacant
