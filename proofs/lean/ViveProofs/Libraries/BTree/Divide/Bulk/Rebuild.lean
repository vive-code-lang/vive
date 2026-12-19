-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Close
import ViveProofs.Libraries.BTree.Divide.Bulk.Send

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem rebuild (g : Layout p q) (x : Entry.Needle v) (buf : Buffer (moving x) small)
    (slots : Insert.SlotsReady v old_) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (linked : Linked x links) (nodes : small.nodes.Same w)
    (out : Repack.Built (moving x).dense.toStore path 20 40 0 (moving x).n k w top)
    (stage : (moving x).Transit small 0 src dst l) :
    Runs p pol q m (post x small m) 31 (sending x links w l top 0 src dst) := by
  let x_ := source x stage.src linked slots.links
  have room : 40+5*x_.data.n≤v.nodes.size := by
    change 40+5*(staying x).n≤v.nodes.size
    have := v.length
    have := (staying x).last
    omega
  obtain ⟨_,_,_,after,run_,h,z,stop,rfl,rfl,eq,_,built⟩ :=
    Repack.worker (p:=p) (pol:=pol) (m:=m) g.build x_ v.nodes v.root.toUInt64 v.topNode room v.words
  subst after
  have tail_ := close (m:=m) (pol:=pol) g x buf slots reserve stage.src linked stage.save nodes out built
  have length : v.n-(moving x).n=(staying x).n := by rw [moved,remains]
  have data : dst=(moving x).cells := stage.dst.done
  intro s
  refine At.write (g.body.site 31) 26 0 rfl ?_
  refine At.call g.repack (g.body.site 32) (fun u => ((u.set 42 z.slot).put 45 20).set 46 (reg stop))
    run_ rfl (Resident.restore_three rfl) ?_
  refine At.write (g.body.site 33) 47 0 rfl ?_
  refine At.set (g.body.site 34) (moving x).n.toUInt64 rfl ?_
  refine At.write (g.body.site 35) 29 0 rfl ?_
  refine At.rebase tail_ ?_
  unfold recycle sending
  rw [Nat.sub_zero,length,data,show v.free.toNat.toUInt64=v.free from UInt64.ofNat_toNat]
  rfl

theorem transfer (g : Layout p q) (x : Entry.Needle v) (buf : Buffer (moving x) small)
    (slots : Insert.SlotsReady v old_) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (linked : Linked x links) (nodes : small.nodes.Same w)
    (out : Repack.Built (moving x).dense.toStore path 20 40 0 (moving x).n k w top) :
    Runs p pol q m (post x small m) 21 (sending x links w small.links top (moving x).n v.cells small.cells) := by
  have go : ∀ i src dst l, (moving x).Transit small i src dst l →
      Runs p pol q m (post x small m) 21 (sending x links w l top i src dst) := by
    intro i
    induction i with
    | zero =>
      intro src dst l stage s
      refine Resident.testEq (i:=0) (j:=0) (g.body.site 21) rfl rfl (by decide) (by decide) ?_ (by omega)
      exact fun _ => rebuild g x buf slots reserve linked nodes out stage s
    | succ i ih =>
      intro src dst l stage s
      refine Resident.testEq (j:=0) (g.body.site 21) rfl rfl (Nat.lt_of_le_of_lt stage.low (moving x).fit)
        (by decide) (by omega) ?_
      exact fun _ => send g x linked slots.links buf stage ih s
  exact go _ _ _ _ (.start buf)

end ViveProofs.Libraries.BTree.Divide.Bulk
