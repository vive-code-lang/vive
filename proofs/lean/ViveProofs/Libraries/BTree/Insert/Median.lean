-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Output
import ViveProofs.Libraries.BTree.Insert.Step

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {w : Indices} {x : Entry.Needle v} {r : Row}

/-- Only the newly promoted separator can narrow the previous
    search interval or name a resident at this level. -/
theorem median (g : Layout p q v.projection) (next : Loop p pol q m x root h)
    (b : Block w a (h+1) r) (pool : Pool w (outside++(r.part a).pages) s) (size : 20*(v.cells.size/4+3) ≤ w.size)
    (stock : Allowance w outside (r.part a) v.cells.size) (order : Binds v.toStore lo r.slots)
    (low : i < r.count) (left : w.map (r.child i).addr < 9) (right : w.map (r.child (i+1)).addr < 9)
    (range : Entry.Window x (lo+r.start i) (lo+r.stop (i+1))) :
    Runs p pol q m 47 (chosen x root w s a i (r.child i).addr) (post x root w outside (r.part a) (h+2) lo m) := by
  have := b.hdr.size
  have := b.hdr.bound
  have := pool.width
  have high : i+1 ≤ r.count := by omega
  have tail := r.end_ high
  have after := r.next low
  have bound := order.bound
  have live : lo+r.stop i < v.n := by unfold Row.stop at tail;omega
  obtain ⟨_,value,cmp,tag⟩ := Entry.RankKey.worker (pol:=pol) (m:=m) g.pick x.ready live
  intro frame
  refine At.bin (g.body.site 47) (add a 1) rfl ?_
  refine At.bin (g.body.site 48) (add (a+1) i) rfl ?_
  refine Indices.load (g.body.site 49) w (i:=a+1+i) rfl rfl (by omega) (by omega) ?_
  rw [b.read.key i low,order.key low]
  refine At.clear (g.body.site 50) 35 rfl ?_
  refine At.borrow (g.body.site 51) v.entries rfl ?_
  refine At.call g.links.pick (g.body.site 52) (·.put 35 value) cmp rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 70) 44 rfl ?_
  refine At.eq (g.body.site 53) value rfl ?_ ?_
  · intro tie
    have hit := x.toLookup.hit live (tie ▸ tag)
    have exact_ : post x root w outside (r.part a) (h+2) lo m true (answer x root w s (.resident (v.slot (lo+r.stop i)))) m :=
      ⟨w,s,_,r.part a,rfl,rfl,rfl,.refl b pool,.hit hit⟩
    exact At.rebase (resident g .median exact_) rfl
  intro different
  refine At.eq (g.body.site 58) value rfl ?_ ?_
  · intro less
    have gt := x.cut.lt live (less ▸ tag)
    have window : Entry.Window x (lo+r.start (i+1)) (lo+r.stop (i+1)) :=
      ⟨by omega,range.upper,fun j yes => ⟨by have := x.toLookup.less live (less ▸ tag) yes;omega,(range.mayHit j yes).2⟩⟩
    refine At.bin (g.body.site 59) (add a 11) rfl ?_
    refine At.bin (g.body.site 60) (add (a+11) i) rfl ?_
    refine Indices.load (g.body.site 61) w (i:=a+11+i) rfl rfl (by omega) (by omega) ?_
    rw [show a+11+i=a+10+(i+1) by omega,b.read.child (i+1) high (by omega)]
    exact At.rebase (step (pos:=i) g next b pool size stock order high right window) rfl
  intro greater
  have gt : value=2 := tag.values.resolve_left greater |>.resolve_left different
  have window : Entry.Window x (lo+r.start i) (lo+r.stop i) :=
    ⟨range.lower,x.cut.gt live (gt ▸ tag),fun j yes => ⟨(range.mayHit j yes).1,x.toLookup.more (gt ▸ tag) yes⟩⟩
  exact At.rebase (step (pos:=i) g next b pool size stock order (by omega) left window) rfl

end ViveProofs.Libraries.BTree.Insert
