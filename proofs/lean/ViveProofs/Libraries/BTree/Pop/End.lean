-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pop.Code

namespace ViveProofs.Libraries.BTree.Pop.End

open Vive.Core Reference Library IndexedSort Pages

theorem worker (g : Layout p q) (last : Bool) (x : Indexed v) :
    Produces p pol (Machine.frame q (args v last none)) m (post v last m) := by
  let init := (Bank.empty.set 0 (some v.object)).set 1 (reg last.toNat)
  refine Produces.start g.body (n:=13) (s:=init) ?_ rfl
  refine Records.unpack (g.body.site 0) (TakeSlot.parts v) rfl ?_
  refine At.write (g.body.site 1) 11 v.n.toUInt64 rfl ?_
  refine Resident.testEq (g.body.site 2) (j:=0) rfl rfl v.fit (by decide) ?_ ?_
  · intro none_
    refine Records.pack (g.body.site 3) (TakeSlot.parts v) rfl ?_
    exact At.finish (g.body.site 4) (args v last none) rfl ⟨v,rfl,rfl,.empty none_⟩
  intro nonzero
  have live : 0 < v.n := by omega
  rcases x.tree with ⟨_,_,z⟩|⟨a,h,s⟩
  · omega
  obtain ⟨_,_,_,mem,ran,u,head,slot,t,pages,rfl,rfl,same,reduced,gone⟩ :=
    Extreme.worker (pol:=pol) (m:=m) g.descend last s.root.live s.root.distinct v.words
      (UInt64.toNat_lt v.freeNode) (s.positive live)
  subst mem
  let i := rank last v
  have low : i<v.n := by unfold i rank;split <;> omega
  have end_ : Extreme.index last a.slots=i := by unfold Extreme.index;rw [s.length];rfl
  rw [end_] at gone
  have key := (s.keys.remove gone low).1
  subst slot
  rw [s.addr] at ran
  let edit (s : Bank) := ((s.set 3 u.slot).set 8 (reg head)).set 12 (reg (v.slot i))
  refine At.call g.get (g.body.site 5) edit ran ?_ (restore_three rfl) ?_
  · have eq : reg v.freeNode.toNat=word v.freeNode := by
      unfold reg
      rw [show v.freeNode.toNat.toUInt64=v.freeNode from UInt64.ofNat_toNat]
    unfold Extreme.args Prepare.args
    rw [eq];rfl
  have close := TakeSlot.finish (j:=12) (arg:=reg last.toNat) (P:=post v last m) (pol:=pol) (m:=m)
    g.take g.pop (.inr rfl) (g.body.site 6) (g.body.site 7) (g.body.site 8) s x.links low reduced gone
    (fun out taken => ⟨out,rfl,rfl,.taken taken⟩)
  exact At.rebase close rfl

end ViveProofs.Libraries.BTree.Pop.End
