-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader.Relations
import ViveProofs.Libraries.Resident.KeySort.Rows

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Compare

def code (cmp : String) : List Instr :=
  [.step (.borrowCell 5 0 (.reg 1)) 1 7,
   .step (.borrow 4 5 ⟨true,[0]⟩) 2 2,
   .step (.borrowCell 7 0 (.reg 2)) 3 8,
   .step (.borrow 6 7 ⟨true,[0]⟩) 4 4,
   .step (.set 3 (.lit 1)) 5 5,
   .step (.call cmp [] [4,6,3] []) 9 9,
   .ret true,
   .ret false,
   .step (.endLoans [4,5]) 7 7,
   .step (.endLoans [4,5,6,7]) 6 6]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 4
  relation : StructuralKeys.Related .order p cmp.proc projection

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  let t ← target p q 5
  return ⟨t,(← body? q (code t.name) 4).down,(← StructuralKeys.relate p t.proc .order projection).down⟩

def args (v : Rows) (i j : Nat) (r : Option Value) : Slots := #[v.slot,reg i,reg j,r]

theorem worker {v : Rows} (g : Layout p q v.plan) (a : i < v.n) (b : j < v.n) (initial : Option Value) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (args v i j initial)) m true (args v i j (word r)) m ∧
      Rank v.order (v.values i) (v.values j) r := by
  have one := v.ready i a
  have two := v.ready j b
  obtain ⟨_,rank,ran,cmp⟩ := g.relation pol m _ _ one.2 two.2
  have output : ∃ n, Returns p pol n (Machine.frame q (args v i j initial)) m true (args v i j (word rank)) m := by
    apply Produces.returns
    let s := (((Bank.empty.set 0 v.slot).set 1 (reg i)).set 2 (reg j)).set 3 initial
    refine Produces.start g.body (n := 8) (s := s) ?_ rfl
    refine Rows.borrow (g.body.site 0) v a rfl rfl ?_
    refine Keys.take (g.body.site 1) one.1 rfl ?_
    refine Rows.borrow (g.body.site 2) v b rfl rfl ?_
    refine Keys.take (g.body.site 3) two.1 rfl ?_
    refine At.set (g.body.site 4) 1 rfl ?_
    refine At.call g.cmp (g.body.site 5) (·.put 3 rank) ran rfl (restore_set rfl) ?_
    refine At.advance (g.body.site 9) (ok := true) (t := s.put 3 rank) (after := m) rfl ?_
    exact At.finish (g.body.site 6) (args v i j (word rank)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,done⟩ := output
  exact ⟨fuel,rank,done,cmp.values,cmp.left,cmp.right⟩

end Compare

end ViveProofs.Libraries.Resident.KeySort
