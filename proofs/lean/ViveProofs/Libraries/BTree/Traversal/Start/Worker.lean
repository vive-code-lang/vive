-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Start.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Start

theorem worker (g : Layout p q) (v : Arena) (r : UInt64) (tree : Shape v z) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (args v r none)) m out.isSome (args v r out) mem ∧
      Acquired v r (position v r) pol (needed v z) m out mem := by
  have ran : Produces p pol (Machine.frame q (args v r none)) m (answer v r pol (needed v z) m) := by
    obtain ⟨_,read⟩ := Nodes.worker (p:=p) (pol:=pol) (m:=m) g.alloc.fields v
    obtain ⟨_,path,mem,get,claim⟩ := Path.worker (p:=p) (pol:=pol) (m:=m) g.alloc.allocate v tree
    refine Produces.start g.body (n:=8) (s:=base v r) ?_ rfl
    refine At.call g.alloc.nodes (g.body.site 0) (fun s => (s.set 4 (ref v.table)).set 5 (reg v.root)) read rfl
      (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.call g.alloc.path (g.body.site 1) (·.set 6 (path.bind Indices.slot)) get rfl
      (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    cases path with
    | none =>
      refine Resident.dropRef (g.body.site 10) v.table rfl ?_
      exact At.finish (g.body.site 11) (args v r none) rfl ⟨none,rfl,rfl,.unavailable claim⟩
    | some t => exact fill g claim tree
  obtain ⟨n,_,_,mem,run_,out,rfl,rfl,post⟩ := ran
  exact ⟨n,out,mem,run_,post⟩

end Start

end Traversal

end ViveProofs.Libraries.BTree
