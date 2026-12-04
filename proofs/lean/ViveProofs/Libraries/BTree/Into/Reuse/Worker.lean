-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Reuse.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Reuse

private theorem header (v : Arena) (s : Cursor) (x : Interval) :
    args v s x ++ Array.replicate 12 none = packed 14 (Bank.empty.set 0 (some (value v s x))) := by
  apply initialSlots (n:=2) (args v s x) _ rfl _ 12
  intro i n; simp [Bank.set,Bank.empty,show 0≠i by omega]

theorem worker (body : Body q code 12) (fit : Fits v z) (enough : sized v) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v s x)) m (!decide x.live) (result v s x) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n:=14) (s:=Bank.empty.set 0 (some (value v s x))) ?_ (header v s x)
  refine Records.unpack (body.site 0) (Step.fields v s x) rfl ?_
  refine At.write (body.site 1) 9 x.length.toUInt64 rfl ?_
  refine testZero (body.site 2) ok.items.fits rfl ?_ ?_
  · intro blank
    have no : ¬x.live := by unfold Interval.live; unfold Interval.length at blank; omega
    have k := prepare (p:=p) (pol:=pol) (m:=m) (s:=s) body (root_ok fit.tree).1 enough
    simp only [result,if_neg no,decide_eq_false no,Bool.not_false]
    -- Rebuild the empty sparse header while retaining every original cell.
    unfold Step.fields value
    rw [blank]
    exact At.rebase k rfl
  · intro nz
    have live_ : x.live := by unfold Interval.length at nz; unfold Interval.live; omega
    refine Records.pack (body.site 15) (Step.fields v s x) rfl ?_
    refine At.finish (body.site 16) (args v s x) rfl ?_
    simp [StructuralKeys.Owned.output,result,live_]

end Reuse

end Into

end ViveProofs.Libraries.BTree
