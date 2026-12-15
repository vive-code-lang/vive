-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Finish

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem shift (g : Layout p q) (plan : Plan v a i key j) :
    Runs p pol q m 7 (opened v v.nodes a i key val) (post v a i key val j m) := by
  obtain ⟨area,low,small⟩ := plan.bound
  have := area.size
  have := v.words
  intro frame
  refine Indices.load (g.body.site 7) v.nodes (i:=a) rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 8) (add a 1) rfl ?_
  refine At.bin (g.body.site 9) (add (a+1) i) rfl ?_
  refine Resident.testEq (g.body.site 10) (i:=i) rfl rfl (by omega) (v.nodes.sized a) ?_ ?_
  · intro last
    have cp : copy v.nodes v.nodes a i := by unfold copy;rw [last,Nat.sub_self];exact .empty _
    exact At.rebase (finish g plan cp) rfl
  intro _
  refine At.bin (g.body.site 11) (add (a+1+i) 1) rfl ?_
  refine At.bin (g.body.site 12) (IndexedSort.subtract low) rfl ?_
  let x : WordCopy.Input := ⟨v.nodes,a+1+i,a+1+i+1,v.nodes.map a-i,v.words,by omega,by omega,by omega⟩
  have valid : WordCopy.fits x.w x.src x.dst x.n := by unfold WordCopy.fits;simp only [x];omega
  obtain ⟨_,_,_,_,ran,u,rfl,rfl,done⟩ := WordCopy.worker (p:=p) (pol:=pol) (m:=m) g.proof x
  cases done with
  | denied bad => exact (bad valid).elim
  | done _ cp =>
    refine At.call g.cp (g.body.site 13) (fun s => s.set 5 u.slot) ran rfl (restore_set rfl) ?_
    exact At.rebase (finish g plan cp) rfl

end ViveProofs.Libraries.BTree.Insert.Leaf
