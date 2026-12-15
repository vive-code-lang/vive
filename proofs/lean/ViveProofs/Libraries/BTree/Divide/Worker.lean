-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Route

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem create (g : Layout p q v.projection) (x : Entry.Needle v) (avail : Insert.Available v)
    (on : (moving x).n≠0) : Runs p pol q m (post false x pol m) 7 (counted x) := by
  have cap : capacity x=(moving x).capacity := if_neg on
  obtain ⟨_,ok,mem,ran,receipt⟩ := Vacancy.Init.worker (m:=m) (pol:=pol) g.fresh (moving x).fit
  have paid : Vacancy.Allocation.Receipt pol m (capacity x) ok mem := by rw [cap];exact receipt
  intro s
  cases ok
  · refine At.call g.init (g.body.site 7) id ran rfl (restore_keep rfl) ?_
    exact At.finish (g.body.site 27) (args false x v none) rfl ⟨v,none,rfl,.refused paid⟩
  obtain ⟨small,image,buf⟩ := Buffer.fresh (moving x) receipt
  change Returns _ _ _ _ _ true (Vacancy.Init.args _ (some (Vacancy.Allocation.image m (moving x).capacity))) _ at ran
  rw [←image] at ran
  refine At.call g.init (g.body.site 7) (·.set 7 (some small.object)) ran rfl (restore_set rfl) ?_
  refine Resident.Stable.move (val:=small.object) (g.body.site 8) rfl ?_
  refine At.borrow (g.body.site 9) v.entries rfl ?_
  refine At.write (g.body.site 10) 8 v.n.toUInt64 rfl ?_
  refine Resident.dropRef (g.body.site 11) v.entries rfl ?_
  exact At.rebase (route g avail on buf image paid) rfl

theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (avail : Insert.Available v) :
    Produces p pol (Machine.frame q (args false x v none)) m (post false x pol m) := by
  have tree (on : v.n≠0) : ∃ t h, Pages.Placed v t h := by
    obtain ⟨_,_,_,stock⟩ := live avail on
    exact ⟨_,_,stock.toPlaced⟩
  obtain ⟨_,ran⟩ := Count.worker (m:=m) (pol:=pol) g.size x tree
  unfold Count.result at ran
  rw [←moved] at ran
  let init := (Bank.empty.set 0 (some v.object)).set 1 (ref x.needle)
  have first := Traversal.initialSlots (n:=3) (args false x v none) init rfl (by
    intro i low;simp [init,Bank.empty,Bank.set,show 0≠i by omega,show 1≠i by omega]) 12
  refine Produces.start g.body (n:=15) (s:=init) ?_ first
  refine At.write (g.body.site 0) 14 0 rfl ?_
  refine At.borrow (g.body.site 1) v.object rfl ?_
  refine At.call g.count (g.body.site 2) (fun s => (s.set 4 (reg (moving x).n)).set 5 (reg (high x).toNat))
    ran rfl (restore_pair rfl) ?_
  refine At.clear (g.body.site 28) 3 rfl ?_
  refine Resident.testEq (g.body.site 3) (j:=0) rfl rfl (moving x).fit (by decide) ?_ ?_
  · exact fun zero => At.rebase (empty g zero) rfl
  exact fun on => At.rebase (create g x avail on) rfl

end ViveProofs.Libraries.BTree.Divide
