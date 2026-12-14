-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Advance.Select

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Advance

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  (w : Layout p q) {g : Region} {s : Tape} (x : Top g s)

include w

private theorem read (u : Bank) : PC p pol q x m 2 (base g s u) := by
  let ptr := s.pop.used
  have fits : s.path.size < UInt64.size := x.ready.fits
  have big := x.used
  have room : ptr+2 ≤ s.path.size := x.enough
  have used : s.used = ptr+2 := by unfold ptr Tape.pop; dsimp; omega
  have first : s.used.toUInt64 - 2 = ptr.toUInt64 := by rw [used]; simp
  have second : s.used.toUInt64 - 1 = (ptr+1).toUInt64 := by rw [used,show ptr+2=(ptr+1)+1 by omega,dec]
  refine At.bin (w.body.site 2) first rfl ?_
  refine At.bin (w.body.site 3) second rfl ?_
  refine Indices.load (w.body.site 4) s.path (i:=ptr) rfl rfl (by omega) (by omega) ?_
  rw [x.head]
  refine Indices.load (w.body.site 5) s.path (i:=ptr+1) rfl rfl (by omega) (by omega) ?_
  rw [x.key,show ptr+1=s.used-1 by omega]
  have fit := (frameFits x.node g.r x.live).2
  refine Resident.testLE (w.body.site 6) (i:=9) (by decide) fit rfl rfl ?_ ?_
  · intro high
    exact At.rebase (leaf w x ((encoded x).mp high)) rfl
  · intro low
    exact At.rebase (branch w x (fun h => Nat.not_le_of_gt low ((encoded x).mpr h))) rfl

theorem worker (g : Region) (s : Tape) (ok : g.Ready s (g.at_ i)) (low : i < g.v.n) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args g s none)) m true (args g out (reg (g.v.slot i))) m ∧
      g.Ready out (g.past i) ∧ g.Changed s out := by
  obtain ⟨x,hit⟩ := Top.read ok (ahead g.v g.r low)
  have ix := at_inj hit
  subst i
  have run_ : Produces p pol (Machine.frame q (args g s none)) m (result g s x.rank m) := by
    refine Produces.start w.body (n:=18) (s:=base g s Bank.empty) ?_ rfl
    refine testZero (w.body.site 0) ok.height rfl ?_ (fun _ => read w x Bank.empty)
    intro zero
    have := x.used
    omega
  obtain ⟨n,_,_,_,ran,t,rfl,rfl,rfl,post⟩ := run_
  exact ⟨n,t,ran,post⟩

theorem empty (g : Region) (s : Tape) (nil_ : s.used = 0) :
    ∃ cost, Returns p pol cost (Machine.frame q (args g s none)) m false (args g s none) m := by
  apply Produces.returns
  refine Produces.start w.body (n:=18) (s:=base g s Bank.empty) ?_ rfl
  refine testZero (i:=s.used) (w.body.site 0) (by rw [nil_]; decide) rfl ?_ (fun no => (no nil_).elim)
  intro _
  exact At.finish (w.body.site 1) (args g s none) rfl ⟨rfl,rfl,rfl⟩

end Advance

end Traversal

end ViveProofs.Libraries.BTree
