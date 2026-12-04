-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Probe.Worker
import ViveProofs.Libraries.BTree.Relations.Merge.Worker
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Scan

def code (probe merge : String) : List Instr :=
  [.step (.bin .shr 6 (.reg 3) (.lit 4)) 1 1,
   .step (.cmp .le (.reg 2) (.reg 6)) 2 4,
   .step (.call probe [] [0, 1, 2, 4, 5] []) 3 6,
   .ret true,
   .step (.call merge [] [0, 1, 2, 3, 4, 5] []) 5 6,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  probe : Target p
  merge : Target p
  body : Body q (code probe.name merge.name) 1
  probeJob : Probe.Layout p probe.proc key
  mergeJob : Merge.Layout p merge.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let probe ← target p q 2
  let merge ← target p q 4
  let body ← body? q (code probe.name merge.name) 1
  return ⟨probe,merge,body.down,
    ← Probe.inspect p probe.proc key,
    ← Merge.inspect p merge.proc key⟩

def widths (t : Trees) := if t.a.n ≤ t.b.n/16 then [firstWidth t] else Merge.costs t

def spec (t : Trees) (pol : RunPolicy) (w : Bool) (m : Memory) : Post := fun ok vals mem =>
  ∃ i j ans, ok = ans.isSome ∧ vals = Merge.args t w i j ans ∧ decided (t.holds w 0 0) ans ∧ Bill pol m (widths t) ok mem

theorem worker (t : Trees) (w : Bool) (g : Layout p q t.a.projection) :
    ∃ n i j ans mem, Returns p pol n (Machine.frame q (Merge.args t w 0 0 none)) m ans.isSome (Merge.args t w i j ans) mem ∧
      decided (t.holds w 0 0) ans ∧ Bill pol m (widths t) ans.isSome mem := by
  have proof : Produces p pol (Machine.frame q (Merge.args t w 0 0 none)) m (spec t pol w m) := by
    refine Produces.start g.body (n:=7) (s:=Merge.base t w 0 0 Bank.empty) ?_ rfl
    have bit : t.b.n.toUInt64 >>> 4 = (t.b.n/16).toUInt64 := shifted t.b.fit 4 (by decide)
    have smaller : t.b.n/16 < UInt64.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.b.fit
    refine At.compute (g.body.site 0) 6 bit rfl ?_
    refine Resident.testLE (g.body.site 1) t.a.fit smaller rfl rfl ?_ ?_
    · intro alt
      obtain ⟨_,i,r,mem,ran,result,bill⟩ := Probe.worker (m:=m) (pol:=pol) t g.probeJob w
      refine At.call g.probe (g.body.site 2) (fun s => (s.set 2 (reg (count_ t.a i))).set 5 (wordOf r)) ran rfl
        (by exact Nat.le_refl 5) (restore_pair (by simp) (by simp) rfl) ?_
      have receipt : spec t pol w m r.isSome (Merge.args t w i 0 r) mem :=
        ⟨i,0,r,rfl,rfl,result,by simpa [widths,alt] using bill⟩
      cases r
      · exact At.finish (g.body.site 6) _ (by rfl) receipt
      · exact At.finish (g.body.site 3) _ (by rfl) receipt
    · intro alt
      obtain ⟨_,i,j,r,mem,ran,result,bill⟩ := Merge.worker (m:=m) (pol:=pol) t w g.mergeJob
      refine At.call g.merge (g.body.site 4) (fun s => ((s.set 2 (reg (count_ t.a i))).set 3 (reg (count_ t.b j))).set 5 (wordOf r)) ran rfl
        (by exact Nat.le_refl 6) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
      have receipt : spec t pol w m r.isSome (Merge.args t w i j r) mem :=
        ⟨i,j,r,rfl,rfl,result,by simpa [widths,show ¬ t.a.n ≤ t.b.n/16 by omega] using bill⟩
      cases r
      · exact At.finish (g.body.site 6) _ (by rfl) receipt
      · exact At.finish (g.body.site 5) _ (by rfl) receipt
  obtain ⟨n,_,_,mem,ran,i,j,ans,rfl,rfl,res⟩ := proof
  exact ⟨n,i,j,ans,mem,ran,res⟩

end Scan

end Relations

end ViveProofs.Libraries.BTree
