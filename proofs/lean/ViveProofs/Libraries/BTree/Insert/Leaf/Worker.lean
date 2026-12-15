-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Shift

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

/-- A prepared cut and the sparse free stack suffice. Leaf
    insertion needs no further allocation or comparison. -/
theorem worker (g : Layout p q) (plan : Plan v a i key j) :
    Produces p pol (Machine.frame q (args v a i (some key) (some val))) m (post v a i key val j m) := by
  let s := ((((Bank.empty.set 0 (some v.object)).set 1 (reg a)).set 2 (reg i)).set 3 (some key)).set 4 (some val)
  have init := Traversal.initialSlots (n:=5) (args v a i (some key) (some val)) s rfl (by
    intro k lo
    simp [s,Bank.set,Bank.empty,show 0≠k by omega,show 1≠k by omega,show 2≠k by omega,
      show 3≠k by omega,show 4≠k by omega]) 16
  have t : v.top.toNat.toUInt64=v.top := UInt64.ofNat_toNat
  have f : v.free.toNat.toUInt64=v.free := UInt64.ofNat_toNat
  have more := shift (pol:=pol) (m:=m) (val:=val) g plan
  refine Produces.start g.body (n:=21) (s:=s) ?_ init
  refine Records.unpack (g.body.site 0) (Entry.Replace.original v) rfl ?_
  refine Resident.testEq (g.body.site 1) (i:=v.free.toNat) (j:=0) (by rw [f];rfl) rfl (UInt64.toNat_lt _) (by decide) ?_ ?_
  · intro fresh
    have nil_ : v.free=0 := by rw [←f,fresh];rfl
    refine At.write (g.body.site 2) 14 v.top rfl ?_
    refine At.bin (g.body.site 3) (add v.top.toNat 1) (by rw [t];rfl) ?_
    refine At.jump (g.body.site 4) ?_
    refine At.rebase more ?_
    unfold opened pick free top
    simp only [if_pos fresh]
    rw [show reg v.top.toNat=word v.top from congrArg word t,show reg 0=word v.free by rw [nil_];rfl]
    rfl
  intro reused
  have eq : pick v=v.free.toNat-1 := if_neg reused
  have fit := plan.space.inside
  have width := v.width
  obtain ⟨_,ok⟩ := plan.slots
  have links := ok.links
  refine At.bin (g.body.site 5) (IndexedSort.subtract (show 1≤v.free.toNat by omega)) (by rw [f];rfl) ?_
  rw [←eq]
  refine Indices.load (g.body.site 6) v.links (i:=pick v) rfl rfl (by omega) (by omega) ?_
  refine At.rebase more ?_
  unfold opened free top
  simp only [if_neg reused]
  rw [show reg v.top.toNat=word v.top from congrArg word t]
  rfl

end ViveProofs.Libraries.BTree.Insert.Leaf
