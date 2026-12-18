-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Decide.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Decide

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (w : Bool) (g : Layout p q t.a.projection)
include g

private theorem scan (u : Trees) (order_ : t.a.projection = u.a.projection)
    (same : u.holds w 0 0 ↔ t.holds w 0 0) (plan : Plan t w (Scan.widths u)) (s : Bank) :
    PC p pol q t w m 22 (ordered t u w s) := by
  have valid_ {ans mem} (claim : decided (u.holds w 0 0) ans)
      (cost : Bill pol m (Scan.widths u) ans.isSome mem) : post t w pol m ans.isSome (args t w ans) mem :=
    ⟨ans,rfl,rfl,fun y h => (claim y h).trans same,_,plan,cost⟩
  have bit : u.b.n.toUInt64 >>> 4 = (u.b.n/16).toUInt64 := shifted u.b.fit 4 (by decide)
  have fits : u.b.n/16 < UInt64.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) u.b.fit
  refine At.bin (g.body.site 22) bit rfl ?_
  refine Resident.testLE (g.body.site 23) u.a.fit fits rfl rfl ?_ ?_
  · intro alt
    have job : Probe.Layout p g.probe.proc u.a.projection := order_ ▸ g.probeJob
    obtain ⟨_,ans,mem,ran,claim,bill⟩ := Probe.worker (pol:=pol) (m:=m) u job w
    have result := valid_ claim (by simpa [Scan.widths,alt] using bill)
    refine At.call g.probe (g.body.site 24) (·.set 11 (wordOf ans)) ran rfl (restore_set rfl) ?_
    cases ans with
    | none =>
      refine erase (g.body.site 38) rfl ?_
      exact At.finish (g.body.site 30) (args t w none) rfl result
    | some v =>
      refine erase (g.body.site 37) rfl ?_
      refine Resident.Stable.move (g.body.site 25) (val:=.word (number v)) rfl ?_
      exact At.finish (g.body.site 26) (args t w (some v)) rfl result
  · intro alt
    have job : Merge.Layout p g.merge.proc u.a.projection := order_ ▸ g.mergeJob
    have broad : ¬ u.a.n ≤ u.b.n/16 := by omega
    obtain ⟨_,ans,mem,ran,claim,bill⟩ := Merge.worker (pol:=pol) (m:=m) u w job
    have result := valid_ claim (by simpa [Scan.widths,broad] using bill)
    refine At.call g.merge (g.body.site 27) (·.set 12 (wordOf ans)) ran rfl (restore_set rfl) ?_
    cases ans with
    | none =>
      refine erase (g.body.site 40) rfl ?_
      exact At.finish (g.body.site 30) (args t w none) rfl result
    | some v =>
      refine erase (g.body.site 39) rfl ?_
      refine Resident.Stable.move (g.body.site 28) (val:=.word (number v)) rfl ?_
      exact At.finish (g.body.site 29) (args t w (some v)) rfl result

private theorem search (active : Active t w) (unsettled : Boundary.cut t w none) (s : Bank) :
    PC p pol q t w m 16 ((bank t w s).put 8 2) := by
  refine At.lt (g.body.site 16) t.b.fit t.a.fit rfl rfl ?_ ?_
  · intro flip
    refine erase (g.body.site 36) rfl ?_
    refine At.set (g.body.site 17) t.a.n.toUInt64 rfl ?_
    refine At.set (g.body.site 18) t.b.n.toUInt64 rfl ?_
    refine At.set (g.body.site 19) t.a.n.toUInt64 rfl ?_
    refine At.borrow (g.body.site 20) t.b.object rfl ?_
    refine At.borrow (g.body.site 21) t.a.object rfl ?_
    have eq : t.flip.holds w 0 0 ↔ t.holds w 0 0 := by rw [active.size flip];exact Trees.disjoint.symm
    have plan : Plan t w (Scan.widths t.flip) := by simpa [smaller,flip] using Plan.search active unsettled
    exact At.rebase (scan t w g t.flip t.order eq plan) rfl
  · intro flip
    have plan : Plan t w (Scan.widths t) := by simpa [smaller,flip] using Plan.search active unsettled
    exact At.rebase (scan t w g t rfl Iff.rfl plan) rfl

theorem select (active : Active t w) (s : Bank) : PC p pol q t w m 12 (bank t w s) := by
  obtain ⟨_,res,ran,cut⟩ := Boundary.worker (m:=m) (pol:=pol) t g.boundsJob active.l active.r w
  refine At.call g.bounds (g.body.site 12) (·.put 8 (Boundary.encode res)) ran rfl
    (restore_set rfl) ?_
  cases res with
  | none =>
    refine Merge.test (g.body.site 13) true rfl ?_
    exact search t w g active cut s
  | some b =>
    refine Merge.test (g.body.site 13) false (by cases b <;> rfl) ?_
    refine erase (g.body.site 35) rfl ?_
    refine Scan.testBit (g.body.site 14) b rfl ?_
    exact At.finish (g.body.site 15) (args t w (some b)) rfl
      ⟨_,rfl,rfl,Boundary.pick cut active.l active.r,[],.edge active cut,.done⟩

end Decide

end Relations

end ViveProofs.Libraries.BTree
