-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Store

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference Pages
open Resident.Stable (Indices)
variable {v : Arena} {i : Nat}

theorem bindSlots (keys : Binds v.toStore 0 xs) (edit : Removed ys xs i (pick v)) (c : Cut v.toStore k i) (space : Space v) :
    Binds (store v k val i c space) 0 ys := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := edit
  have := keys.bound
  simp only [List.length_append] at this
  refine ⟨by change 0+(l++pick v::r).length ≤ v.n+1;simp;omega,?_⟩
  intro j hi
  rw [Nat.zero_add]
  change (l++pick v::r)[j]?=some (splice v.slot l.length (pick v) j)
  by_cases before : j<l.length
  · rw [List.getElem?_append_left before,splice,if_neg (by omega),if_pos before]
    simpa using keys.left.at_ _ before
  rw [List.getElem?_append_right (by omega)]
  by_cases equal : j=l.length
  · rw [equal,Nat.sub_self,put];rfl
  rw [splice,if_neg equal,if_neg before]
  have index := keys.right.at_ (j-l.length-1) (by simp only [List.length_append,List.length_cons] at hi;omega)
  rw [show j-l.length=(j-l.length-1)+1 by omega,List.getElem?_cons_succ]
  simpa only [show 0+l.length+(j-l.length-1)=j-1 by omega] using index

def updated (v : Arena) (w : Indices) (width : w.size < UInt64.size) (k val : Value) (i : Nat)
    (c : Cut v.toStore k i) (space : Space v) : Arena :=
  {v with toStore:=store v k val i c space,nodes:=w,words:=width,top:=(top v).toUInt64,free:=(free v).toUInt64}

theorem slots (s : SlotsReady v holes) (g : Supply v holes) (c : Cut v.toStore k i) :
    SlotsReady (updated v w width k val i c g.toSpace) holes.tail := by
  let out := updated v w width k val i c g.toSpace
  have bound : out.cells.size=v.cells.size := by simp [out,updated,store]
  have high : out.top.toNat=top v := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt g.limit v.width)
  have ok : free v < UInt64.size := by unfold free;split;decide;exact v.links.sized _
  have fresh : out.free.toNat=free v := UInt64.toNat_ofNat_of_lt' ok
  have unique : holes.tail.Nodup := by cases holes;exact .nil;exact (List.nodup_cons.mp s.unique).2
  change SlotsReady out _
  refine ⟨by rw [bound];exact s.links,by rw [high,bound];exact g.limit,by rw [high];exact g.count,?_,
    unique,?_,fresh.trans g.head_,g.chain⟩
  · intro j live
    rw [high]
    change splice v.slot i (pick v) j < top v
    rcases rank c.bound live with rfl|⟨old,yes,rfl⟩
    · rw [put];exact g.used
    rw [other];exact Nat.lt_of_lt_of_le (s.used _ yes) g.old
  intro j mem
  have ne : pick v ≠ j := fun eq => g.fresh (eq ▸ mem)
  obtain ⟨low,none_⟩ := s.empty j (List.mem_of_mem_tail mem)
  rw [high]
  exact ⟨Nat.lt_of_lt_of_le low g.old,by simpa [out,updated,store,ne] using none_⟩

end ViveProofs.Libraries.BTree.Insert.Leaf
