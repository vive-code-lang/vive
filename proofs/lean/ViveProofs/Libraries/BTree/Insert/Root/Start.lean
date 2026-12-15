-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Index
import ViveProofs.Libraries.BTree.Insert.Walk

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Entry.Needle v} {w : Indices} {t z : Part}

theorem begin_ (g : Layout p q v.projection) (stock : Stock v t h s)
    (init : Completed v.nodes w t z h d free) (small : w.map z.addr < 9) :
    Runs p pol q m 23 (opened x z.addr w free) (result x v.nodes t h m) := by
  obtain ⟨r,eq,b⟩ := init.root.live.unpack
  have pre := init.stock stock
  have same : z.slots=r.slots := congrArg Part.slots eq
  have length := (congrArg List.length init.order).trans stock.length
  have bound : z.slots.length ≤ v.cells.size := by rw [length];exact v.length
  have allowance := Allowance.root (w:=w) bound
  have window : Entry.Window x 0 (0+r.slots.length) := by
    rw [Nat.zero_add,←same,length];exact .whole x
  have pool : Pool w z.pages free := pre.pool
  have keys : Binds v.toStore 0 r.slots := same ▸ pre.keys
  have go := walk (m:=m) (pol:=pol) g x z.addr d w r z.addr free [] 0 1 b
    (eq ▸ pool) pre.reserved (eq ▸ allowance) (b.hdr.count ▸ small) keys window
  rw [←eq] at go
  intro frame
  refine At.write (g.body.site 23) 20 z.addr.toUInt64 rfl ?_
  refine At.write (g.body.site 24) 21 1 rfl ?_
  refine (go frame).weaken ?_
  rintro _ _ _ ⟨u,out,pos,now,rfl,rfl,rfl,step,hit⟩
  have root : Root u now d :=
    ⟨step.live,fun on => Nat.lt_of_lt_of_le (init.root.branch on) step.count,step.growth.unique⟩
  exact ⟨u,now,d,out,pos,rfl,by rw [step.addr],rfl,
    ⟨root,init.depth,step.slots.trans init.order,init.edit.trans step.growth⟩,hit⟩

end ViveProofs.Libraries.BTree.Insert
