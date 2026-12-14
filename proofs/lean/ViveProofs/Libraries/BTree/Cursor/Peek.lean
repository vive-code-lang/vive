-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Next
import ViveProofs.Libraries.BTree.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

namespace Peek

def code (get : String) : List Instr :=
  [.step (.scalar 3 (.project 1 ⟨false,[1]⟩)) 1 1,
   .step (.call get [] [0, 3, 2] []) 2 3,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) :=
  Delegate p q code 1 (fun q => PLift (Body q Handle.code 2))

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  delegate p q 1 code 1 (fun q => body? q Handle.code 2)

theorem worker (g : Layout p q) (v : Arena) (r : UInt64) (s : Tape) (bound : k ≤ v.n) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v r k s none)) m (visit v r k).isSome
      (args v r k s (output v r k)) m := by
  obtain ⟨_,got⟩ := readCurrent (pol:=pol) (m:=m) (p:=p) g.inner.down v r bound
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=state v r k s) ?_ rfl
  refine At.write (g.body.site 0) 3 (handleAt v r k).toUInt64 rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 2 (output v r k)) got rfl (restore_set rfl) ?_
  cases (visit v r k).isSome
  · exact At.finish (g.body.site 3) (args v r k s (output v r k)) rfl ⟨rfl,rfl,rfl⟩
  · exact At.finish (g.body.site 2) (args v r k s (output v r k)) rfl ⟨rfl,rfl,rfl⟩

end Peek

end Cursor

end ViveProofs.Libraries.BTree
