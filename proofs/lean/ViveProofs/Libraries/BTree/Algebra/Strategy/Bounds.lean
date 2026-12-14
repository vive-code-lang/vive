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

private theorem skew (s : Bank) : PC p q pol m t f.kind 27 (base t f.kind s) := by
  have bit : t.b.n.toUInt64 >>> 4 = (t.b.n/16).toUInt64 := shifted t.b.fit 4 (by decide)
  have low : t.b.n/16 < UInt64.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.b.fit
  refine At.bin (g.body.site 27) bit rfl ?_
  refine Resident.testLE (g.body.site 28) t.a.fit low rfl rfl ?_ ?_
  · intro small
    cases f
    · refine At.write (g.body.site 29) 5 4 rfl ?_
      exact At.rebase (written (g.body.site 30) (.leftFound small)) rfl
    · refine At.write (g.body.site 29) 5 6 rfl ?_
      exact At.rebase (written (g.body.site 30) (.leftMissing small)) rfl
  intro _
  cases f
  · refine test (g.body.site 31) true rfl ?_
    have b : t.a.n.toUInt64 >>> 4 = (t.a.n/16).toUInt64 := shifted t.a.fit 4 (by decide)
    have l : t.a.n/16 < UInt64.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.a.fit
    refine At.bin (g.body.site 32) b rfl ?_
    refine Resident.testLE (g.body.site 33) t.b.fit l rfl rfl ?_ ?_
    · intro sm
      refine At.set (g.body.site 34) 5 rfl ?_
      exact At.rebase (written (g.body.site 35) (.rightFound sm)) rfl
    · intro _
      exact At.rebase (same (g.body.site 36) (g.body.site 37)) rfl
  · exact test (g.body.site 31) false rfl (At.rebase (same (g.body.site 36) (g.body.site 37)) rfl)

def ranks (t : Trees) (f : Filtering) (a b : UInt64) (s : Bank) := ((separated t f s).put 9 a).put 10 b

private theorem select (s : Bank) (lo : 0<t.a.n) (hi : 0<t.b.n)
    (a : t.tieRank 0 (t.b.n-1) r) (b : t.tieRank (t.a.n-1) 0 u) : PC p q pol m t f.kind 17 (ranks t f r u s) := by
  refine At.eq (g.body.site 17) r rfl ?_ ?_
  · intro eq
    subst r
    exact At.rebase (apart (g.body.site 19) (g.body.site 20) f (Selection.separated a hi)) rfl
  intro _
  refine At.eq (g.body.site 18) u rfl ?_ ?_
  · intro eq
    subst u
    exact At.rebase (apart (g.body.site 19) (g.body.site 20) f (Boundary.before b lo)) rfl
  intro _
  refine At.eq (g.body.site 21) r rfl ?_ ?_
  · intro eq
    subst r
    refine At.write (g.body.site 22) 5 (f.touch false).word (by cases f <;> rfl) ?_
    exact At.rebase (written (g.body.site 23) (f.sole false (Selection.soleFirst lo hi a))) rfl
  intro _
  refine At.eq (g.body.site 24) u rfl ?_ ?_
  · intro eq
    subst u
    refine At.write (g.body.site 25) 5 (f.touch true).word (by cases f <;> rfl) ?_
    exact At.rebase (written (g.body.site 26) (f.sole true (Selection.soleLast lo hi b))) rfl
  intro _
  exact At.rebase (skew t g f) rfl

def bank (t : Trees) (f : Filtering) (s : Bank) := ((((separated t f s).set 9 none).set 10 none).put 13 0).put 14 1

theorem extrema (s : Bank) (l : 0<t.a.n) (r : 0<t.b.n) : PC p q pol m t f.kind 13 (bank t f s) := by
  obtain ⟨_,lo,one,h⟩ := Extrema.worker (pol:=pol) (m:=m) t g.inner l r false true
  obtain ⟨_,hi,two,j⟩ := Extrema.worker (pol:=pol) (m:=m) t g.inner l r true false
  refine At.borrow (g.body.site 13) t.a.object rfl ?_
  refine At.borrow (g.body.site 14) t.b.object rfl ?_
  refine At.call g.target (g.body.site 15) (·.put 9 lo) one rfl (restore_set rfl) ?_
  refine At.call g.target (g.body.site 16) (·.put 10 hi) two rfl (restore_set rfl) ?_
  let cleared := ((((bank t f s).put 9 lo).put 10 hi).set 7 none).set 8 none
  refine At.advance (g.body.site 40) (ok:=true) (t:=cleared) (after:=m) rfl ?_
  exact At.rebase (fun v => select t g f v l r h j) rfl

end Strategy

end Algebra

end ViveProofs.Libraries.BTree
