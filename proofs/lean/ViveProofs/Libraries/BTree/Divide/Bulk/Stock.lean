-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Holes

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v}

def rebuilt (a : (moving x).Drained 0 cells) (w l : Indices) (top free : Nat) (fit : w.size<UInt64.size) : Arena :=
  ⟨retained x a,w,l,20,top.toUInt64,0,v.top,free.toUInt64,fit⟩

theorem kept (slots : Insert.SlotsReady v old) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (a : (moving x).Drained 0 cells) (built : Repack.Built (retained x a) v.nodes 20 40 0 (staying x).n h w stop)
    (free : Holes (moving x) cells (moving x).n l xs) :
    (staying x).Kept (rebuilt a w l stop (Insert.head xs) (built.size.symm ▸ v.words)) := by
  let u := rebuilt a w l stop (Insert.head xs) (built.size.symm ▸ v.words)
  have capacity : u.cells.size=v.cells.size := a.size
  have n : u.n=(staying x).n := rfl
  have size : u.nodes.size=v.nodes.size := built.size
  have links : u.links.size=v.links.size := free.same.size
  have room : 20*(u.cells.size/4+3)≤u.nodes.size := by rw [capacity,size];exact reserve
  obtain ⟨row,stock⟩ := built.stock (v:=u) rfl rfl rfl room
  have count : v.top.toNat=u.n+xs.length := by
    have sum := free.count
    have low := (moving x).last
    have left := remains x
    have moved_ := moved x
    omega
  have ready : Insert.SlotsReady u xs :=
    ⟨by rw [links,capacity];exact slots.links,by rw [capacity];exact slots.capacity,count,
      fun _ lt => slots.used _ ((staying x).live lt),free.unique,free.empty,
      UInt64.toNat_ofNat_of_lt' free.fit,free.chain⟩
  exact ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,⟨built.id_,built.size⟩,free.same,capacity,rfl,
    ⟨_,ready⟩,.inr ⟨row,_,_,stock⟩⟩

end ViveProofs.Libraries.BTree.Divide
