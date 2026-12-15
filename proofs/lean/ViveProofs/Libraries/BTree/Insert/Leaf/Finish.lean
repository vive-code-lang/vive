-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Plan

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {w : Indices} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem write (c : Cut v.toStore key j) (space : Space v)
    (site : q.code[pc]?=some (.step (.sput src pos dst) y z))
    (held : readIndexed (packed n s) src = .ok (v.n,v.cells))
    (index : readArg (packed n s) pos = .ok (pick v).toUInt64)
    (item : liveAt (packed n s) dst = .ok (.record [key,val]))
    (next : At p pol q n y m ((s.set dst none).set src (some (store v key val j c space).entries)) P) :
    At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next
  have fit := Nat.lt_trans space.inside v.width
  simp [runOp,held,index,item,UInt64.toNat_ofNat_of_lt' fit,space.vacant,store,Store.entries,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem finish (g : Layout p q) (plan : Plan v a i key j) (cp : copy v.nodes w a i) :
    Runs p pol q m 14 (prepared v w a i key val) (post v a i key val j m) := by
  obtain ⟨area,low,small⟩ := plan.bound
  have fit := Nat.lt_trans plan.space.inside v.width
  have done := changed area low small fit cp
  let u := filled v.nodes w a i (pick v)
  have width : u.size<UInt64.size := done.edit.size ▸ v.words
  let out := updated v u width key val j plan.cut plan.space
  have size : w.size=v.nodes.size := WordCopy.Copied.size cp
  have := area.size
  have := v.words
  intro frame
  refine Indices.store (g.body.site 14) w (i:=a+1+i) (j:=pick v) rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 15) (add (v.nodes.map a) 1) rfl ?_
  refine Indices.store (g.body.site 16) (w.write (a+1+i) (pick v)) (i:=a) (j:=v.nodes.map a+1) rfl rfl rfl
    (by rw [Indices.size_write];omega) (by omega) ?_
  refine Records.pack (g.body.site 17) [key,val] rfl ?_
  refine write plan.cut plan.space (g.body.site 18) rfl rfl rfl ?_
  refine Records.pack (g.body.site 19) (Entry.Replace.original out) rfl ?_
  exact At.finish (g.body.site 20) (args out a i none none) rfl ⟨_,rfl,rfl,rfl,plan.save done width⟩

end ViveProofs.Libraries.BTree.Insert.Leaf
