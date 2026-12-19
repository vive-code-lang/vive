-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Rebuild

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v small : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

def head (x : Entry.Needle v) (up : Bool) := (side x up).prev (side x up).n

def prepared (x : Entry.Needle v) (small : Arena) (path links : Indices) (up : Bool) (s : Bank) :=
  let b := frame x {old v with links:=links} {old small with nodes:=path} s
  (b.set 11 (reg (head x up))).set 14 (reg (head x (!up)))

private theorem arrange (g : Layout p q) (x : Entry.Needle v) (small : Arena)
    (more : Runs p pol q m P 18 (prepared x small path links (high x))) :
    Runs p pol q m P 14 (prepared x small path links false) := by
  intro s
  have fit : (high x).toNat<UInt64.size := by cases high x <;> decide
  refine Resident.testEq (g.body.site 14) (j:=0) rfl rfl fit (by decide) ?_ ?_
  · intro same
    have f : high x=false := by cases e : high x <;> simp [e] at same ⊢
    rw [f] at more
    exact more s
  intro diff
  have t : high x=true := by cases e : high x <;> simp [e] at diff ⊢
  rw [t] at more
  refine At.set (g.body.site 15) (head x false).toUInt64 rfl ?_
  refine At.set (g.body.site 16) (head x true).toUInt64 rfl ?_
  refine At.set (g.body.site 17) (head x false).toUInt64 rfl ?_
  exact At.rebase more rfl

theorem build (g : Layout p q) (x : Entry.Needle v) (buf : Buffer (moving x) small)
    (slots : Insert.SlotsReady v old_) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (linked : Linked x links) (same : small.nodes.Same path) :
    Runs p pol q m (post x small m) 14 (prepared x small path links false) := by
  let d := (moving x).dense
  have room : 40+5*d.n≤path.size := by rw [same.size];exact buf.space
  obtain ⟨_,_,_,after,run_,h,w,stop,rfl,rfl,eq,_,built⟩ :=
    Repack.worker (p:=p) (pol:=pol) (m:=m) g.build (d.source small.links)
      path small.root.toUInt64 small.topNode room (same.size.symm ▸ small.words)
  subst after
  rw [Append.Dense.params,Append.Dense.params] at run_
  have nodes := same.trans (show path.Same w from ⟨built.id_,built.size⟩)
  have move := transfer (pol:=pol) (m:=m) g x buf slots reserve linked nodes built
  apply arrange g x small
  intro s
  refine At.write (g.body.site 18) 16 1 rfl ?_
  refine At.call g.repack (g.body.site 19) (fun b => ((b.set 33 w.slot).put 36 20).set 37 (reg stop))
    run_ rfl (Resident.restore_three rfl) ?_
  refine At.set (g.body.site 20) (moving x).n.toUInt64 rfl ?_
  refine At.rebase move ?_
  unfold sending prepared old Store.entries
  rw [Nat.sub_self,Nat.sub_zero,buf.empty,buf.freeNode,buf.top,buf.free]
  rfl

end ViveProofs.Libraries.BTree.Divide.Bulk
