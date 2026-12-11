-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Probe

def code (cmp : String) : List Instr :=
  [.step (.load 6 0 (.reg 3)) 1 7,
   .step (.borrowCell 4 1 (.reg 6)) 2 7,
   .step (.borrow 7 4 ⟨true,[0]⟩) 3 3,
   .step (.set 5 (.lit 1)) 4 4,
   .step (.call cmp [] [7, 2, 5] []) 5 5,
   .step (.drop 7) 6 6,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 2
  rank : StructuralKeys.Related .order p cmp.proc projection

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  let t ← target p q 4
  return ⟨t,(← body? q (code t.name) 2).down,(← StructuralKeys.relate p t.proc .order projection).down⟩

def args (v : Arena) (needle : Value) (at_ : Nat) (pair order : Option Value) :=
  #[ref v.table,ref v.entries,ref needle,reg at_,pair,order]

theorem worker {v : Arena} (g : Layout p q v.projection) (valid : v.projection.Ready needle)
    (hit : v.Points a i) (initial : Option Value) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (args v needle a none initial)) m true
      (args v needle a (ref (v.pair i)) (word r)) m ∧ Rank v.order (v.key i) needle r := by
  obtain ⟨_,rank,cmp,rel⟩ := g.rank pol m _ _ (v.valid _ hit.rank) valid
  have proof : ∃ fuel, Returns p pol fuel (Machine.frame q (args v needle a none initial)) m true
      (args v needle a (ref (v.pair i)) (word rank)) m := by
    let s := ((((Bank.empty.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref needle)).set 3 (reg a)).set 5 initial
    apply Produces.returns
    refine Produces.start g.body (n:=8) (s:=s) ?_ rfl
    refine v.load (g.body.site 0) hit.inside hit.equal rfl rfl ?_
    refine v.toStore.borrow (g.body.site 1) hit.rank (.inl rfl) rfl ?_
    refine At.borrow (g.body.site 2) (v.key i) rfl ?_
    refine At.write (g.body.site 3) 5 1 rfl ?_
    refine At.call g.cmp (g.body.site 4) (·.put 5 rank) cmp rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine Resident.dropRef (g.body.site 5) (v.key i) rfl ?_
    exact At.finish (g.body.site 6) (args v needle a (ref (v.pair i)) (word rank)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,ran⟩ := proof
  exact ⟨fuel,rank,ran,rel⟩

end Probe

end ViveProofs.Libraries.BTree
