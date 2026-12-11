-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace RankKey

def code (cmp : String) : List Instr :=
  [.step (.load 4 0 (.reg 3)) 1 7,
   .step (.borrowCell 6 1 (.reg 4)) 2 7,
   .step (.borrow 7 6 ⟨true,[0]⟩) 3 3,
   .step (.set 5 (.lit 1)) 4 4,
   .step (.call cmp [] [7, 2, 5] []) 8 8,
   .step (.drop 6) 6 6,
   .ret true,
   .ret false,
   .step (.endLoans [7]) 5 5]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 2
  cmpJob : StructuralKeys.Related .order p cmp.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let cmp ← target p q 4
  let body ← body? q (code cmp.name) 2
  return ⟨cmp,body.down,
    (← StructuralKeys.relate p cmp.proc .order key).down⟩

def args (v : Arena) (needle : Value) (at_ : Nat) (hit order : UInt64) :=
  #[some v.table,some v.entries,ref needle,reg at_,word hit,word order]

theorem worker {v : Arena} (g : Layout p q v.projection) (valid : v.projection.Ready needle)
    (hit : v.Points a i) (old order : UInt64) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (args v needle a old order)) m true
      (args v needle a (v.slot i).toUInt64 r) m ∧ Rank v.order (v.key i) needle r := by
  obtain ⟨_,rank,cmp,rel⟩ := g.cmpJob pol m _ _ (v.valid _ hit.rank) valid
  have proof : ∃ fuel, Returns p pol fuel (Machine.frame q (args v needle a old order)) m true
      (args v needle a (v.slot i).toUInt64 rank) m := by
    let s := (((((Bank.empty.set 0 (some v.table)).set 1 (some v.entries)).set 2 (ref needle)).set 3 (reg a)).put 4 old).put 5 order
    apply Produces.returns
    refine Produces.start g.body (n:=8) (s:=s) ?_ rfl
    refine v.load (g.body.site 0) hit.inside hit.equal rfl rfl ?_
    refine v.toStore.borrow (g.body.site 1) hit.rank (.inr rfl) rfl ?_
    refine At.borrow (g.body.site 2) (v.key i) rfl ?_
    refine At.write (g.body.site 3) 5 1 rfl ?_
    refine At.call g.cmp (g.body.site 4) (·.put 5 rank) cmp rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine At.clear (g.body.site 8) 7 rfl ?_
    refine Resident.dropRef (g.body.site 5) (v.pair i) rfl ?_
    exact At.finish (g.body.site 6) (args v needle a (v.slot i).toUInt64 rank) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,ran⟩ := proof
  exact ⟨fuel,rank,ran,rel⟩

end RankKey

end Entry

end ViveProofs.Libraries.BTree
