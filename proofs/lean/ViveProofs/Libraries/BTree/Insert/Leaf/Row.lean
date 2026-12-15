-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Edit
import ViveProofs.Libraries.BTree.Insert.Ascend
import ViveProofs.Libraries.BTree.Pages.LeafResult

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Pages
open Resident.Stable (Indices)
variable {w u : Indices} {r : Row} {c : Window}

theorem localRow (x : Block w a 0 (c.wrap (.one .gap))) (room : w.map a<9)
    (f : Filled w u a c.left.count k) :
    Block u a 0 (c.wrap (.more .gap k (.one .gap))) := by
  let new := Row.more .gap k (.one .gap)
  have n := x.hdr.count
  simp only [Window.count,Row.count] at n
  have count : (c.wrap new).count=w.map a+1 := by simp only [new,Window.count,Row.count];omega
  have hdr : Header u a 0 (c.wrap new).count :=
    ⟨x.hdr.toExtent.moved f.edit.toSame,by omega,f.count.trans count.symm,fun h => f.marker.trans (x.hdr.marker h)⟩
  have read : Read u (a+c.left.count) 0 new :=
    Read.fork (by omega) (by rw [show a+c.left.count+1=a+1+c.left.count by omega];exact f.here) (by omega)
  have border : Border w u a 0 c.left.count c.right.count 0 1 := by
    refine ⟨f.left,by omega,fun i hi => ?_,by omega⟩
    have hit := f.right (c.left.count+i) (by omega) (by omega)
    rw [show a+1+(c.left.count+i)+1=a+c.left.count+1+1+i by omega,
      show a+1+(c.left.count+i)=a+c.left.count+0+1+i by omega] at hit
    exact hit
  have gone := x.kids.leaf.1
  have empty : c.rest=[] := by simpa [Row.pages,Part.gap,Window.rest] using gone
  have child : Ready u 0 .gap := ⟨.gap,by omega⟩
  exact ⟨hdr,c.replace x.read read border,c.rejoin x.kids f.edit (by simp [Clear,empty]) (Family.fork child child)⟩

structure Added (w u : Indices) (h : Nat) (before now : Part) (i slot : Nat) : Prop where
  live : Live u h now
  addr : now.addr=before.addr
  count : w.map before.addr ≤ u.map now.addr
  pages : now.pages=before.pages
  slots : Removed now.slots before.slots i slot
  edit : Changed w u now.pages

theorem addKey (b : Block w a 0 r) (low : i≤r.count) (room : r.count<9) (f : Filled w u a i k) :
    ∃ t, Added w u 1 (r.part a) t i k := by
  obtain ⟨c,eq,pos⟩ := Window.select r low
  rw [(b.kids i low).isGap] at eq
  have old : Block w a 0 (c.wrap (.one .gap)) := eq ▸ b
  have mark := localRow old (b.hdr.count ▸ room) (pos ▸ f)
  let t := (c.wrap (.more .gap k (.one .gap))).part a
  have pages : t.pages=[a] := by simp only [t,Row.part,mark.kids.leaf.1]
  have prior : (r.part a).pages=[a] := by simp only [Row.part,b.kids.leaf.1]
  have n := f.count
  have before := Side.flat (c.family.mp old.kids).1
  have slots : Removed t.slots (r.part a).slots i k := by
    refine ⟨c.left.prev,c.right.next,?_,?_,by omega⟩
    · simp [t,Row.part,Row.slots,Part.gap,List.append_assoc]
    simp [eq,Row.part,Row.slots,Part.gap]
  exact ⟨t,mark.live,rfl,show w.map a ≤ u.map a by omega,pages.trans prior.symm,slots,pages ▸ f.edit⟩

end ViveProofs.Libraries.BTree.Insert.Leaf
