-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorCompare
import ViveProofs.Libraries.BinaryHeap.Storage
import ViveProofs.Libraries.StructuralKeys.Reader.Relations

namespace ViveProofs.Libraries.BinaryHeap.Compare

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

structure Layout (p : Checked) (q : CheckedProc) (key : Plan) where
  compare : Target p
  body : Body q (VectorCompare.code compare.name) 2
  order : StructuralKeys.Related .order p compare.proc key

def inspect (p : Checked) (q : CheckedProc) (k : Plan) : Option (Layout p q k) := do
  let t ← target p q 3
  return ⟨t,(←body? q (VectorCompare.code t.name) 2).down,(←StructuralKeys.relate p t.proc .order k).down⟩

def args (cap : Nat) (xs : Storage) (i j : Nat) (tag : Option Value) :=
  #[ref (.buffer cap xs),reg i,reg j,tag]

theorem worker (g : Layout p q k) (ready : Ready k xs) (left : i<xs.size) (right : j<xs.size) :
    ∃ cost c, Returns p pol cost (Machine.frame q (args cap xs i j none)) m true (args cap xs i j (word c)) m ∧
      Rank k.order (contents xs i) (contents xs j) c := by
  obtain ⟨n,c,ran,cmp⟩ := g.order pol m _ _ (ready.keys _ left) (ready.keys _ right)
  let a : VectorCompare.Input := ⟨xs,cap,i.toUInt64,j.toUInt64,m,pol⟩
  have hit : a.compared p g.compare.proc (some c) n := by
    simp only [VectorCompare.Input.compared,a,UInt64.toNat_ofNat_of_lt' (ready.fit left),
      UInt64.toNat_ofNat_of_lt' (ready.fit right),at_ left,at_ right]
    exact ⟨_,rfl,ran⟩
  exact ⟨_,c,a.executes g.compare g.body hit,cmp⟩

end ViveProofs.Libraries.BinaryHeap.Compare
