-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Remove.Code

namespace ViveProofs.Libraries.BTree.Remove.Pair

open Vive.Core Reference Library IndexedSort Pages
variable {v : Arena} {x : Entry.Needle v} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem noItem (miss : x.rank=none) (h : Missed v out) :
    post .pair x m false (fields .pair out x.needle none) m :=
  ⟨out,by rw [miss];rfl,by rw [miss];rfl,.miss miss h⟩

private theorem empty (g : Layout p q v.projection) (x : Entry.Needle v) (idx : Indexed v)
    (zero : v.nodes.size=0) (nothing : v.n=0) :
    Produces p pol (Machine.frame q (fields .pair v x.needle none)) m (post .pair x m) := by
  have absent := x.toLookup.all.empty nothing.symm
  obtain ⟨_,deletion⟩ := Delete.empty (pol:=pol) (m:=m) g.run_ x zero
  obtain ⟨_,shrink⟩ := Delete.noRoot (p:=p) (pol:=pol) (m:=m) (free:=v.freeNode.toNat) g.root zero
  refine start (slot:=none) g deletion ?_
  refine At.call g.shrink (g.body.site 3) id shrink rfl (restore_keep rfl) ?_
  refine Records.pack (g.body.site 9) (TakeSlot.parts v) ?_ ?_
  · unfold state TakeSlot.current
    rw [show reg v.freeNode.toNat=word v.freeNode from congrArg word UInt64.ofNat_toNat]
    rfl
  exact At.finish (g.body.site 10) (fields .pair v x.needle none) rfl (noItem absent (.same idx))

private theorem absent (g : Layout p q v.projection) (s : Placed v a h) (space : v.cells.size ≤ v.links.size)
    (edit : Reduced v.nodes u (h+1) a b v.freeNode.toNat free old) (miss : x.rank=none)
    (same : b.slots=a.slots) :
    At p pol q 13 3 m (state x u free none) (post .pair x m) := by
  have width : u.size < UInt64.size := edit.custody.edit.size ▸ v.words
  obtain ⟨_,_,_,mem,ran,t,c,d,head,more,rfl,rfl,keep,reset⟩ :=
    Shrink.worker (p:=p) (pol:=pol) (m:=m) g.root edit.live (edit.custody.unique s.root.distinct) width
      (edit.custody.free_.fit (UInt64.toNat_lt v.freeNode) width)
  subst mem
  have fit : t.size < UInt64.size := reset.custody.edit.size ▸ width
  let out := Pages.restore v t fit c.addr head
  have result := missed s space edit same reset fit
  rw [edit.addr,s.addr] at ran
  let apply_ (b : Bank) := ((b.set 3 t.slot).set 6 (reg c.addr)).set 8 (reg head)
  refine At.call g.shrink (g.body.site 3) apply_ ran rfl (restore_three rfl) ?_
  refine Records.pack (g.body.site 4) (TakeSlot.parts out) rfl ?_
  exact At.finish (g.body.site 5) (fields .pair out x.needle none) rfl (noItem miss result)

theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (idx : Indexed v) :
    Produces p pol (Machine.frame q (fields .pair v x.needle none)) m (post .pair x m) := by
  rcases idx.tree with ⟨_,zero,nil_⟩|⟨a,h,s⟩
  · exact empty g x idx zero nil_
  obtain ⟨_,_,_,mem,ran,u,head,slot,t,fresh,rfl,rfl,same,red,result⟩ :=
    Delete.worker (pol:=pol) (m:=m) g.run_ x s
  subst mem
  refine start g ran ?_
  cases result with
  | miss no eq => exact absent g s idx.links red no eq
  | @hit i k yes gone =>
    rw [Nat.zero_add] at yes
    have live := ((x.exact_ i).mp yes).1
    have bound := (s.keys.remove gone live).1
    subst k
    have step := TakeSlot.finish (j:=11) (arg:=ref x.needle) (P:=post .pair x m) (pol:=pol) (m:=m)
      g.take g.slot (.inl rfl) (g.body.site 6) (g.body.site 7) (g.body.site 8) s idx.links live red gone
      (fun out taken => ⟨out,by rw [yes];rfl,by rw [yes];rfl,.hit yes taken⟩)
    exact At.rebase step rfl

end ViveProofs.Libraries.BTree.Remove.Pair
