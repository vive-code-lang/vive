-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader.Relations
import ViveProofs.Libraries.BTree.Memory
import ViveProofs.Libraries.IndexedSort.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace RankKey

def code (cmp : String) : List Instr :=
  [.step (.borrowCell 4 0 (.reg 2)) 1 5,
   .step (.borrow 5 4 ⟨true,[0]⟩) 2 2,
   .step (.set 3 (.lit 1)) 3 3,
   .step (.call cmp [] [5, 1, 3] []) 6 6,
   .ret true,
   .ret false,
   .step (.endLoans [4, 5]) 4 4]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 2 (fun t => PLift (StructuralKeys.Related .order p t key))

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 3 code 2 (StructuralKeys.relate p · .order key)

def args (v : Arena) (needle : Value) (i : Nat) (order : Option Value) :=
  #[ref v.entries,ref needle,reg (v.slot i),order]

theorem worker {v : Arena} (g : Layout p q v.projection) (valid : v.projection.Ready needle) (live : i < v.n) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (args v needle i none)) m true
      (args v needle i (word r)) m ∧ Rank v.order (v.key i) needle r := by
  obtain ⟨_,rank,cmp,rel⟩ := g.inner.down pol m _ _ (v.valid _ live) valid
  have proof : ∃ fuel, Returns p pol fuel (Machine.frame q (args v needle i none)) m true
      (args v needle i (word rank)) m := by
    let s := ((Bank.empty.set 0 (ref v.entries)).set 1 (ref needle)).set 2 (reg (v.slot i))
    apply Produces.returns
    refine Produces.start g.body (n:=6) (s:=s) ?_ rfl
    refine v.toStore.borrow (g.body.site 0) live (.inl rfl) rfl ?_
    refine At.borrow (g.body.site 1) (v.key i) rfl ?_
    refine At.set (g.body.site 2) 1 rfl ?_
    refine At.call g.target (g.body.site 3) (·.put 3 rank) cmp rfl (restore_set rfl) ?_
    refine At.endLoans (g.body.site 6) rfl ?_
    exact At.finish (g.body.site 4) (args v needle i (word rank)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,ran⟩ := proof
  exact ⟨fuel,rank,ran,rel⟩

end RankKey

end Entry

end ViveProofs.Libraries.BTree
