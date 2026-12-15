-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Result

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {x : Entry.Needle v}

private def outputs (a b : Arena) (s : Bank) := (s.set 0 (some a.object)).set 2 (some b.object)

theorem route (g : Layout p q v.projection) (avail : Insert.Available v) (on : (moving x).n≠0)
    (buf : Buffer (moving x) small) (image : small.object=Vacancy.Allocation.image m (moving x).capacity)
    (yes : Vacancy.Allocation.Receipt pol m (capacity x) true mem) :
    Runs p pol q mem (post false x pol m) 12 (ready x small) := by
  have next (a b : Arena) (parts : Pieces x small a b) := result g yes (.split on image parts)
  have collect : Runs p pol q mem (post false x pol m) 18 (ready x small) := by
    obtain ⟨_,_,_,after,ran,a,b,rfl,rfl,eq,parts⟩ :=
      Collect.worker (pol:=pol) (m:=mem) g.gather x avail buf
    subst after
    intro s
    refine At.call g.collect (g.body.site 18) (outputs a b) ran rfl (restore_pair rfl) ?_
    exact At.rebase (next a b parts) rfl
  have bulk (h : Bulk.threshold v≤(moving x).n) : Runs p pol q mem (post false x pol m) 16 (ready x small) := by
    have used : v.n≠0 := by have := (moving x).last;omega
    obtain ⟨_,_,_,after,ran,a,b,rfl,rfl,eq,parts⟩ :=
      Bulk.worker (pol:=pol) (m:=mem) g.rebuild x avail buf used h
    subst after
    intro s
    refine At.call g.bulk (g.body.site 16) (outputs a b) ran rfl (restore_pair rfl) (At.jump (g.body.site 17) ?_)
    exact At.rebase (next a b parts) rfl
  have size := (moving x).fit
  have enough : Bulk.threshold v<UInt64.size := by unfold Bulk.threshold;have := v.fit;omega
  intro s
  refine Resident.testLE (g.body.site 12) (show 64<UInt64.size by decide) size rfl rfl ?_ (fun _ => collect s)
  intro _
  refine At.bin (g.body.site 13) (show v.n.toUInt64 >>> 3 = (v.n/8).toUInt64 from shifted v.fit 3 (by decide)) rfl ?_
  refine At.bin (g.body.site 14) (show (v.n/8).toUInt64*3=(Bulk.threshold v).toUInt64 by simp [Bulk.threshold]) rfl ?_
  refine Resident.testLE (g.body.site 15) enough size rfl rfl ?_ ?_
  · exact fun h => At.rebase (bulk h) rfl
  exact fun _ => At.rebase collect rfl

end ViveProofs.Libraries.BTree.Divide
