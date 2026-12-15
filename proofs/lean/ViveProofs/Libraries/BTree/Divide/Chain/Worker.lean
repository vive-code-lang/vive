-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Write

namespace ViveProofs.Libraries.BTree.Divide.Chain

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {w : Indices} {s : Tape}

private theorem finish (g : Layout p q) (x : Slice v) (ready : (region v size).Ready t (x.start+x.n))
    (same : s.path.Same t.path) (edits : x.Edits w z x.n) :
    Runs p pol q m (post x size s w m) 11 (active x t z x.n) := by
  intro b
  refine At.set (g.body.site 11) (x.prev x.n).toUInt64 rfl ?_
  exact At.finish (g.body.site 12) (args x t z (reg (x.prev x.n))) rfl ⟨t,z,rfl,rfl,rfl,ready,same,edits⟩

private theorem gather (g : Layout p q) (x : Slice v) (room : v.cells.size≤w.size)
    (tape : (region v size).Ready s x.start) (on : 0<x.n) :
    Runs p pol q m (post x size s w m) 4 (active x s w 0) := by
  have go : ∀ k i t z, i+k=x.n → i<x.n → (region v size).Ready t (x.start+i) →
      s.path.Same t.path → x.Edits w z i → Runs p pol q m (post x size s w m) 4 (active x t z i) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro i t z len low ready same edits
      apply write g x ready room edits low
      intro out u pos after next frame
      have fit := x.fit
      refine Resident.testEq (g.body.site 10) (i:=x.n-(i+1)) (j:=0) rfl rfl (by omega) (by decide) ?_ ?_
      · intro last
        have eq : i+1=x.n := by omega
        rw [eq] at pos next ⊢
        exact finish g x pos (same.trans after) next frame
      exact fun more => ih (i+1) out u (by omega) (by omega) pos (same.trans after) next frame
  exact go _ 0 s w (Nat.zero_add _) on tape (.refl _) (.start _ _)

theorem worker (g : Layout p q) (x : Slice v) (room : v.cells.size≤w.size) (tape : (region v size).Ready s x.start) :
    Produces p pol (Machine.frame q (args x s w none)) m (post x size s w m) := by
  refine Produces.start g.body (n:=11) (s:=start x s w Bank.empty) ?_ rfl
  refine At.write (g.body.site 0) 10 0 rfl ?_
  refine At.write (g.body.site 1) 6 0 rfl ?_
  refine At.set (g.body.site 2) x.n.toUInt64 rfl ?_
  refine At.lt (g.body.site 3) (i:=0) (by decide) x.fit rfl rfl ?_ ?_
  · exact fun on => gather g x room tape on Bank.empty
  intro off
  have zero : x.n=0 := by omega
  have pos : (region v size).Ready s (x.start+x.n) := by rw [zero];exact tape
  have edits : x.Edits w w x.n := by rw [zero];exact .start _ _
  have done := finish (pol:=pol) (m:=m) (s:=s) g x pos (.refl _) edits Bank.empty
  rw [zero] at done
  exact done

end ViveProofs.Libraries.BTree.Divide.Chain
