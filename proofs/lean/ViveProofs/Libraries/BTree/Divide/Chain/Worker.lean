-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Write

namespace ViveProofs.Libraries.BTree.Divide.Chain

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {w : Indices} {s : Tape}

private theorem gather (g : Layout p q) (x : Slice v) (room : v.cells.size≤w.size)
    (tape : (region v size).Ready s x.start) :
    Runs p pol q m (post x size s w m) 4 (active x s w 0) := by
  have go : ∀ k i t z, i+k=x.n → (region v size).Ready t (x.start+i) →
      s.path.Same t.path → x.Edits w z i → Runs p pol q m (post x size s w m) 4 (active x t z i) := by
    intro k
    induction k with
    | zero =>
      intro i t z len ready same edits b
      have eq : i=x.n := len
      subst i
      refine At.lt (g.body.site 4) x.fit x.fit rfl rfl (by omega) ?_
      intro _
      refine At.set (g.body.site 12) (x.prev x.n).toUInt64 rfl ?_
      exact At.finish (g.body.site 13) (args x t z (reg (x.prev x.n))) rfl ⟨t,z,rfl,rfl,rfl,ready,same,edits⟩
    | succ k ih =>
      intro i t z len ready same edits b
      have low : i<x.n := by omega
      refine At.lt (g.body.site 4) (Nat.lt_trans low x.fit) x.fit rfl rfl ?_ (by omega)
      exact fun _ => write g x ready room edits low
        (fun out u pos after next => ih (i+1) out u (by omega) pos (same.trans after) next) b
  exact go _ 0 s w (Nat.zero_add _) tape (.refl _) (.start _ _)

theorem worker (g : Layout p q) (x : Slice v) (room : v.cells.size≤w.size) (tape : (region v size).Ready s x.start) :
    Produces p pol (Machine.frame q (args x s w none)) m (post x size s w m) := by
  refine Produces.start g.body (n:=12) (s:=start x s w Bank.empty) ?_ rfl
  refine At.write (g.body.site 0) 11 0 rfl ?_
  refine At.write (g.body.site 1) 6 0 rfl ?_
  refine At.set (g.body.site 2) x.n.toUInt64 rfl ?_
  refine At.write (g.body.site 3) 8 0 rfl ?_
  exact gather g x room tape Bank.empty

end ViveProofs.Libraries.BTree.Divide.Chain
