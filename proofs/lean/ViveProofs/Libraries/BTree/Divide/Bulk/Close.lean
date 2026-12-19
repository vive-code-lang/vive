-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Recycle
import ViveProofs.Libraries.BTree.Pages.TransferSlot

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v dst : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem finish (g : Layout p q) (x : Entry.Needle v)
    (top : dst.top=(moving x).n.toUInt64) (gone : (moving x).Drained 0 cells)
    (fit : w.size<UInt64.size) (done : P true (args x (rebuilt gone w l stop head fit) dst) m) :
    Runs p pol q m P 46 (recycle x dst w l cells stop head (moving x).n) := by
  let u := rebuilt gone w l stop head fit
  intro s
  refine At.set (g.body.site 46) dst.top (by rw [top];rfl) ?_
  refine Records.pack (g.body.site 47) (Pages.TakeSlot.parts u) rfl ?_
  refine Records.pack (g.body.site 48) (Pages.TakeSlot.parts dst) rfl ?_
  exact At.finish (g.body.site 49) (args x u dst) rfl done

theorem close (g : Layout p q) (x : Entry.Needle v) (buf : Buffer (moving x) small)
    (slots : Insert.SlotsReady v old_) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (gone : (moving x).Drained 0 cells) (linked : Linked x links) (save : (moving x).Saved 0 small.links l)
    (nodes : small.nodes.Same w) (out : Repack.Built (moving x).dense.toStore path 20 40 0 (moving x).n k w top)
    (back : Repack.Built (retained x gone) v.nodes 20 40 0 (staying x).n h z stop) :
    Runs p pol q m (post x small m) 36
      (recycle x ((moving x).packed w l top (nodes.size.symm ▸ small.words)) z links cells stop v.free.toNat 0) := by
  let dst := (moving x).packed w l top (nodes.size.symm ▸ small.words)
  have room : (moving x).n≤l.size := by rw [save.size];exact Nat.le_trans (moving x).limit buf.links
  have valid : Insert.Available dst := (moving x).ready buf nodes save.toSame out
  refine stack (dst:=dst) g x room save slots gone linked ?_
  intro free xs holes
  have keep := kept slots reserve gone back holes
  exact finish g x rfl gone (back.size.symm ▸ v.words) ⟨_,dst,rfl,rfl,rfl,keep,rfl,nodes,save.toSame,valid⟩

end ViveProofs.Libraries.BTree.Divide.Bulk
