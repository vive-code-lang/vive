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

private theorem read (u : Bank) (init : Option Value) : PC p pol q x m 1 (base g s init u) := by
  let ptr := s.pop.used
  have fits : s.path.size < UInt64.size := x.ready.fits
  have big := x.used
  have room : ptr+2 ≤ s.path.size := x.enough
  have eq : s.used.toUInt64 - 2 = ptr.toUInt64 := by
    have h : ptr+2 = s.used := by unfold ptr Tape.pop; dsimp; omega
    rw [←h]
    simp
  refine At.compute (w.body.site 1) 2 eq rfl ?_
  refine Indices.load (w.body.site 2) s.path (i:=ptr) rfl rfl (by omega) (by omega) ?_
  rw [x.head]
  refine At.compute (w.body.site 3) 5 (inc ptr) rfl ?_
  refine Indices.load (w.body.site 4) s.path (i:=ptr+1) rfl rfl (by omega) (by omega) ?_
  rw [x.key]
  refine At.compute (w.body.site 5) 5 (inc x.addr) rfl ?_
  refine At.compute (w.body.site 6) 5 (add (x.addr+1) x.pos) rfl ?_
  refine g.v.load (w.body.site 7) x.value.inside x.value.equal rfl rfl ?_
  exact At.rebase (choose w x) rfl

theorem worker (g : Region) (s : Tape) (ok : g.Ready s (g.at_ i)) (low : i < g.v.n) (init : Option Value) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args g s init)) m true (args g out (reg (g.v.slot i))) m ∧
      g.Ready out (g.past i) ∧ g.Changed s out := by
  obtain ⟨x,hit⟩ := Top.read ok (ahead g.v g.r low)
  have ix := at_inj hit
  subst i
  have run_ : Produces p pol (Machine.frame q (args g s init)) m (result g s x.rank m) := by
    refine Produces.start w.body (n:=11) (s:=base g s init Bank.empty) ?_ rfl
    refine testZero (w.body.site 0) ok.height rfl ?_ (fun _ => read w x Bank.empty init)
    intro zero
    have := x.used
    omega
  obtain ⟨n,_,_,_,ran,t,rfl,rfl,rfl,post⟩ := run_
  exact ⟨n,t,ran,post⟩

theorem empty (g : Region) (s : Tape) (nil_ : s.used = 0) (init : Option Value) :
    ∃ cost, Returns p pol cost (Machine.frame q (args g s init)) m false (args g s init) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start w.body (n:=11) (s:=base g s init Bank.empty) ?_ rfl
  refine testZero (i:=s.used) (w.body.site 0) (by rw [nil_]; decide) rfl ?_ (fun no => (no nil_).elim)
  intro _
  exact At.finish (w.body.site 24) (args g s init) rfl ⟨rfl,rfl,rfl⟩

end Advance

end Traversal

end ViveProofs.Libraries.BTree
