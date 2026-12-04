-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.BTree.Length.Reader
import ViveProofs.Libraries.BTree.Range.All

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Attach

namespace Count

abbrev Layout (_ : Checked) (q : CheckedProc) := PLift (Body q Length.code 1)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := body? q Length.code 1

end Count

def code (count : String) : List Instr :=
  [.step (.borrow 4 0 ⟨false,[]⟩) 1 1,
   .step (.call count [] [4, 3] []) 4 4,
   .step (.pack 2 [0, 1, 3]) 3 3,
   .ret true,
   .step (.endLoans [4]) 5 5,
   .jump 2]

structure Layout (p : Checked) (q : CheckedProc) where
  count : Target p
  body : Body q (code count.name) 2
  countJob : Count.Layout p count.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let count ← target p q 1
  let body ← body? q (code count.name) 2
  return ⟨count,body.down,
    ← Count.inspect p count.proc⟩

def args (v : Arena) (pos : Value) := #[some v.object,some pos,none]
def output (v : Arena) (pos : Value) := Value.record [v.object,pos,.word v.n.toUInt64]

theorem worker (g : Layout p q) (v : Arena) (pos : Value) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v pos)) m true #[none,none,some (output v pos)] m := by
  let a := (Bank.empty.set 0 (some v.object)).set 1 (some pos)
  obtain ⟨_,len⟩ := Length.count (m:=m) (p:=p) (pol:=pol) g.countJob.down v
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=5) (s:=a) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine At.call g.count (g.body.site 1) (·.set 3 (reg v.n)) len rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.clear (g.body.site 4) 4 rfl (At.jump (g.body.site 5) ?_)
  refine Records.pack (g.body.site 2) [v.object,pos,.word v.n.toUInt64] rfl ?_
  exact At.finish (g.body.site 3) #[none,none,some (output v pos)] rfl ⟨rfl,rfl,rfl⟩

end Attach

end Mutable

end ViveProofs.Libraries.BTree
