-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Collect.Gather

namespace ViveProofs.Libraries.BTree.Divide.Collect

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private def draft (x : Entry.Needle v) (u : Arena) (b : Bank) :=
  (((active x v u.nodes u.links 0 0 u.cells b).set 7 (reg u.root)).put 8 u.topNode).set 12 (reg 1)

private theorem create (g : Layout p q) (x : Entry.Needle v) (ready : Insert.Available v) (buf : Buffer (moving x) small) :
    Runs p pol q m (post x small m) 2 (draft x small) := by
  let d := (moving x).dense
  obtain ⟨_,_,_,after,run_,h,out,stop,rfl,rfl,eq,_,built⟩ :=
    Repack.worker (p:=p) (pol:=pol) (m:=m) g.build (d.source small.links)
      small.nodes small.root.toUInt64 small.topNode buf.space small.words
  subst after
  rw [Append.Dense.params,Append.Dense.params] at run_
  intro s
  refine At.call g.repack (g.body.site 2) (fun s => ((s.set 4 out.slot).put 7 20).set 8 (reg stop))
    run_ rfl (Resident.restore_three rfl) ?_
  exact At.rebase (gather g x ready buf built) rfl

theorem worker (g : Layout p q) (x : Entry.Needle v) (ready : Insert.Available v) (buf : Buffer (moving x) small) :
    Produces p pol (Machine.frame q (args x v small)) m (post x small m) := by
  let init := (((Bank.empty.set 0 (some v.object)).set 1 (some small.object)).set 2 (reg (moving x).n)).set 3 (reg (high x).toNat)
  have begin_ := Traversal.initialSlots (n:=4) (args x v small) init rfl (by
    intro i low
    simp [init,Bank.set,Bank.empty,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,show 3≠i by omega]) 16
  refine Produces.start g.body (n:=20) (s:=init) ?_ begin_
  refine Records.unpack (g.body.site 0) (Pages.TakeSlot.parts small) rfl ?_
  refine At.write (g.body.site 1) 12 1 rfl ?_
  refine At.rebase (fun _ => create g x ready buf Bank.empty) ?_
  unfold Pages.TakeSlot.parts Store.entries
  rw [buf.empty,buf.top,buf.free,buf.freeNode]
  rfl

end ViveProofs.Libraries.BTree.Divide.Collect
