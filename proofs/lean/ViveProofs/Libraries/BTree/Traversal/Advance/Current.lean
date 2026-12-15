-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Advance.Worker
import ViveProofs.Libraries.BTree.Traversal.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal.Advance

def slot (v : Arena) (idx : Option Nat) := idx.bind fun i => reg (v.slot i)

/-- Advance using only the node table and path. A filter can leave
    holes behind the cursor without changing the next resident. -/
theorem current (g : Layout p q) (ready : Current v r s k) :
    let zone := region v r s.path.size
    ∃ cost t, Returns p pol cost (Machine.frame q (args zone s none)) m (visit v r k).isSome
        (args zone t (slot v (visit v r k))) m ∧ Current v r t (after v r k) ∧
      s.path.Same t.path ∧ (visit v r k = none → t=s) := by
  let zone := region v r s.path.size
  cases sel : visit v r k with
  | none =>
    obtain ⟨n,ran⟩ := empty (pol:=pol) (m:=m) g zone s (Current.spent ready sel)
    exact ⟨n,s,ran,by simpa [after,sel] using ready,.refl _,fun _ => rfl⟩
  | some i =>
    obtain ⟨low,eq⟩ := live ready.stack.bound sel
    have enter : Current v r s (at_ r i) := eq ▸ ready
    obtain ⟨n,out,ran,pos,change_⟩ := worker (pol:=pol) (m:=m) g zone s enter low
    have advanced : Current v r out (past r i) := Current.transfer pos change_.toSame
    exact ⟨n,out,ran,by simpa [after,sel] using advanced,change_.toSame,by simp⟩

end Traversal.Advance

end ViveProofs.Libraries.BTree
