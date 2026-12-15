-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Vacant.Path
import ViveProofs.Libraries.BTree.Insert.Probe

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

theorem find (g : Entry.Find.Layout p q v.projection) (ready : Available v) (miss : x.rank=none) :
    ∃ n a i, Returns p pol n (Machine.frame q (Entry.Find.input x)) m false (Entry.Find.args x a i none) m ∧
      Ticket x a i := by
  rcases ready.index with zero|⟨t,h,free,stock⟩
  · obtain ⟨_,ran⟩ := noRoot (x:=x) (pol:=pol) (m:=m) g zero
    exact ⟨_,0,0,ran,ready,miss,.inl rfl⟩
  obtain ⟨r,eq,b⟩ := stock.root.live.unpack
  have len : t.slots=r.slots := congrArg Part.slots eq
  have range : Entry.Window x 0 (0+r.slots.length) := by rw [Nat.zero_add,←len,stock.length];exact .whole x
  have go := walk (m:=m) (pol:=pol) g x miss b (len ▸ stock.keys) range 1
  rw [←eq,stock.addr] at go
  have nonzero : v.root≠0 := by rw [←stock.addr];exact Nat.ne_of_gt b.hdr.positive
  have stmt : Produces p pol (Machine.frame q (Entry.Find.input x)) m (missing x t (h+1) 0 m) := by
    refine Produces.start g.body (n:=10) (s:=Entry.Find.base x Bank.empty) ?_ rfl
    refine testZero (g.body.site 0) ready.width rfl (fun no => (nonzero no).elim) ?_
    intro _
    refine At.set (g.body.site 4) v.root.toUInt64 rfl ?_
    refine At.set (g.body.site 5) 1 rfl ?_
    exact At.rebase go rfl
  obtain ⟨_,_,_,_,ran,a,i,rfl,rfl,rfl,area,hole⟩ := stmt
  refine ⟨_,a,i,ran,ready,miss,.inr ⟨area,fun small => ?_⟩⟩
  obtain ⟨j,index,path⟩ := hole small
  rw [Nat.zero_add] at index
  exact ⟨t,h,free,stock,index ▸ path⟩

end ViveProofs.Libraries.BTree.Insert.Vacant
