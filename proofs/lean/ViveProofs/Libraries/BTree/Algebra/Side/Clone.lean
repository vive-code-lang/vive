-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Open
import ViveProofs.Libraries.BTree.Cursor.Clone
import ViveProofs.Libraries.BTree.Shared.Set.Copy

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

namespace Clone

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q Shared.SetCopy.code 3 (Cursor.Clone.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  delegate p q 2 Shared.SetCopy.code 3 (Cursor.Clone.inspect p)

theorem position {v : Arena} (h : i ≤ v.n) : Cursor.Clone.copyCut v 0 i = i := by
  by_cases ok : i<v.n
  · simp [Cursor.Clone.copyCut,visit,ok]
  · simp [Cursor.Clone.copyCut,visit,ok];omega

theorem dir (v : Arena) (i : Nat) : Cursor.Clone.copyDir v 0 i = 0 := by simp [Cursor.Clone.copyDir]

def args (v : Arena) (i : Nat) (s : Tape) (out : Option Tape) := #[Shared.loan v,own v i s,out.map (value v i)]

theorem worker (g : Layout p q) (h : Prepared v 0 a i) :
    ∃ n b mem, Returns p pol n (Machine.frame q (args v i a none)) m b.isSome (args v i a b) mem ∧
      Acquired v 0 i pol (Cursor.Clone.demand v 0 i a) m b mem := by
  obtain ⟨_,d,mem,ran,receipt,copy⟩ := Cursor.Clone.worker (pol:=pol) (m:=m) g.inner v 0 i a h
  simp only [Cursor.Clone.result,dir,position h.bound] at ran receipt
  have some_ : (d.map (path v i)).isSome = d.isSome := by simp
  rw [←some_] at ran
  obtain ⟨n,run_⟩ := Shared.SetCopy.lift v g.target g.body ran
  rw [some_] at run_
  exact ⟨n,d,mem,by cases d <;> exact run_,receipt⟩

end Clone

end Side

end Algebra

end ViveProofs.Libraries.BTree
