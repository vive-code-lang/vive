-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Field

def code (fields : List Nat) : List Instr := [.step (.borrow 1 0 ⟨true,fields⟩) 1 1,.ret true]
abbrev Layout (q : CheckedProc) (fields : List Nat) := PLift (Body q (code fields) 0)

/-- The loan of a ticket field keeps the ticket and its contents intact. -/
theorem worker (g : Layout q fields) (item key : Value)
    (read : readPlace #[ref item,none] 0 ⟨true,fields⟩ = .ok key) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref item,none]) m true #[ref item,ref key] m := by
  apply Produces.returns
  refine Produces.start g.down (n:=2) (s:=Bank.empty.set 0 (ref item)) ?_ rfl
  refine At.borrow (g.down.site 0) key ?_ ?_
  · change runOp pol #[ref item,none] m (.borrow 1 0 ⟨true,fields⟩) = _
    simp only [runOp,read,bind,Except.bind,pure,Except.pure]
    rfl
  · exact At.finish (g.down.site 1) #[ref item,ref key] rfl ⟨rfl,rfl,rfl⟩

end Field

end ViveProofs.Libraries.BTree
