-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Strategy.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Strategy

open Relations.Merge (test)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (g : Layout p q t.a.projection) (f : Filtering)
include g

private theorem skew (s : Bank) : PC p q pol m t f.kind 29 (sizes t f.kind s) := by
  have bit : t.b.n.toUInt64 >>> 4 = (t.b.n/16).toUInt64 := shifted t.b.fit 4 (by decide)
  have low : t.b.n/16 < UInt64.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.b.fit
  refine At.compute (g.body.site 29) 10 bit rfl ?_
  refine Resident.testLE (g.body.site 30) t.a.fit low rfl rfl ?_ ?_
  · intro small
    cases f
    · exact At.rebase (result g (.probe true) (.leftFound small)) rfl
    · exact At.rebase (result g (.probe false) (.leftMissing small)) rfl
  intro _
  cases f
  · refine test (g.body.site 33) true rfl ?_
    have b : t.a.n.toUInt64 >>> 4 = (t.a.n/16).toUInt64 := shifted t.a.fit 4 (by decide)
    have l : t.a.n/16 < UInt64.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.a.fit
    refine At.compute (g.body.site 34) 10 b rfl ?_
    refine Resident.testLE (g.body.site 35) t.b.fit l rfl rfl ?_ ?_
    · intro sm
      exact At.rebase (result g .right (.rightFound sm)) rfl
    · intro _
      exact At.rebase (same g t .intersection) rfl
  · exact test (g.body.site 33) false rfl (At.rebase (same g t .difference) rfl)

private theorem select (s : Bank) (lo : 0<t.a.n) (hi : 0<t.b.n)
    (a : t.tieRank 0 (t.b.n-1) r) (b : t.tieRank (t.a.n-1) 0 u) : PC p q pol m t f.kind 14 (lows t f.kind r u s) := by
  refine At.eq (g.body.site 14) r rfl ?_ ?_
  · intro eq
    subst r
    exact At.rebase (apart g f (Selection.separated a hi)) rfl
  intro _
  refine At.eq (g.body.site 15) u rfl ?_ ?_
  · intro eq
    subst u
    exact At.rebase (apart g f (Boundary.before b lo)) rfl
  intro _
  cases f
  · refine test (g.body.site 16) true rfl ?_
    refine At.eq (g.body.site 23) r rfl ?_ ?_
    · intro eq
      subst r
      exact At.rebase (result g (.edge false) (.edge false (Selection.soleFirst lo hi a))) rfl
    intro _
    refine At.eq (g.body.site 24) u rfl ?_ ?_
    · intro eq
      subst u
      exact At.rebase (result g (.edge true) (.edge true (Selection.soleLast lo hi b))) rfl
    intro _
    exact At.rebase (skew t g .common) rfl
  · refine test (g.body.site 16) false rfl ?_
    refine At.eq (g.body.site 17) r rfl ?_ ?_
    · intro eq
      subst r
      exact At.rebase (result g (.skip false) (.skip false (Selection.soleFirst lo hi a))) rfl
    intro _
    refine At.eq (g.body.site 18) u rfl ?_ ?_
    · intro eq
      subst u
      exact At.rebase (result g (.skip true) (.skip true (Selection.soleLast lo hi b))) rfl
    intro _
    exact At.rebase (skew t g .absent) rfl

def bank (t : Trees) (k : Kind) (s : Bank) := (((((sizes t k s).set 6 none).set 7 none).put 11 0).put 12 1)

theorem extrema (s : Bank) (l : 0<t.a.n) (r : 0<t.b.n) : PC p q pol m t f.kind 8 (bank t f.kind s) := by
  obtain ⟨_,lo,one,h⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob l r false true
  obtain ⟨_,hi,two,j⟩ := Extrema.worker (pol:=pol) (m:=m) t g.edgeJob l r true false
  refine At.borrow (g.body.site 8) t.a.object rfl ?_
  refine At.borrow (g.body.site 9) t.b.object rfl ?_
  refine At.call g.edge (g.body.site 10) (·.put 6 lo) one rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.call g.edge (g.body.site 11) (·.put 7 hi) two rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine Resident.dropRef (g.body.site 12) t.b.object rfl ?_
  refine Resident.dropRef (g.body.site 13) t.a.object rfl ?_
  exact At.rebase (fun v => select t g f v l r h j) rfl

end Strategy

end Algebra

end ViveProofs.Libraries.BTree
