-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Rows

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Compare

def code (cmp : String) : List Instr :=
  [.step (.set 8 (.reg 1)) 1 1,
   .step (.set 9 (.reg 2)) 2 2,
   .step (.borrowCell 4 0 (.reg 1)) 3 12,
   .step (.borrowCell 5 0 (.reg 2)) 4 11,
   .step (.borrow 6 4 ⟨true,[0]⟩) 5 5,
   .step (.borrow 7 5 ⟨true,[0]⟩) 6 6,
   .step (.set 3 (.lit 1)) 7 7,
   .step (.call cmp [] [6, 7, 3] []) 13 13,
   .step (.drop 5) 9 9,
   .step (.drop 4) 10 10,
   .ret true,
   .step (.drop 4) 12 12,
   .ret false,
   .step (.endLoans [6, 7]) 14 14,
   .jump 8]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 6
  relation : StructuralKeys.Related .order p cmp.proc projection

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  let t ← target p q 7
  return ⟨t,(← body? q (code t.name) 6).down,(← StructuralKeys.relate p t.proc .order projection).down⟩

def args (v : Rows) (i j : Nat) (r : Option Value) : Slots := #[v.slot,reg i,reg j,r]

theorem worker {v : Rows} (g : Layout p q v.plan) (a : i < v.n) (b : j < v.n) (initial : Option Value) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (args v i j initial)) m true (args v i j (word r)) m ∧
      Rank v.order (v.values i) (v.values j) r := by
  have one := v.ready i a
  have two := v.ready j b
  obtain ⟨_,rank,ran,cmp⟩ := g.relation pol m _ _ one.2 two.2
  have output : ∃ n, Returns p pol n (Machine.frame q (args v i j initial)) m true (args v i j (word rank)) m := by
    apply StructuralKeys.Owned.returns
    let s := (((Bank.empty.set 0 v.slot).set 1 (reg i)).set 2 (reg j)).set 3 initial
    refine Produces.start g.body (n := 10) (s := s) ?_ rfl
    refine At.write (g.body.site 0) 8 i.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 9 j.toUInt64 rfl ?_
    refine Rows.borrow (g.body.site 2) v a rfl rfl ?_
    refine Rows.borrow (g.body.site 3) v b rfl rfl ?_
    refine Keys.take (g.body.site 4) one.1 rfl ?_
    refine Keys.take (g.body.site 5) two.1 rfl ?_
    refine At.write (g.body.site 6) 3 1 rfl ?_
    refine At.call g.cmp (g.body.site 7) (·.put 3 rank) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    let end_ := ((((s.put 3 rank).set 4 (ref (v.values i))).set 5 (ref (v.values j))).set 8 (reg i)).set 9 (reg j)
    refine At.advance (g.body.site 13) (ok := true) (t := end_) (after := m) rfl (At.jump (g.body.site 14) ?_)
    refine dropRef (g.body.site 8) (v.values j) rfl ?_
    refine dropRef (g.body.site 9) (v.values i) rfl ?_
    exact At.finish (g.body.site 10) (args v i j (word rank)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,done⟩ := output
  exact ⟨fuel,rank,done,cmp.values,cmp.left,cmp.right⟩

end Compare

end ViveProofs.Libraries.Resident.KeySort
