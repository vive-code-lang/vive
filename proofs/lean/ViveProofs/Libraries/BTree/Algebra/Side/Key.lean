-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read
import ViveProofs.Libraries.BTree.Shared.Set.Open
import ViveProofs.Libraries.BTree.Cursor.Peek

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

abbrev value (v : Arena) (i : Nat) (s : Tape) := Shared.wrap (path v i s)
abbrev own (v : Arena) (i : Nat) (s : Tape) := some (value v i s)
def key (v : Arena) (i : Nat) := member v.toStore (visit v 0 i)

namespace Key

def code (peek : String) : List Instr :=
  [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1,
   .step (.unpack 1 [5]) 2 2,
   .step (.call peek [] [3, 5, 4] []) 3 6,
   .step (.pack 1 [5]) 4 4,
   .step (.borrow 2 4 ⟨true,[0]⟩) 8 8,
   .ret true,
   .step (.pack 1 [5]) 9 9,
   .ret false,
   .step (.endLoans [3, 4]) 5 5,
   .step (.endLoans [3]) 7 7]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (Cursor.Peek.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 2 code 3 (Cursor.Peek.inspect p)

def args (v : Arena) (i : Nat) (s : Tape) (out : Option Value) := #[Shared.loan v,own v i s,out]

/-- Restore the side at the same position before returning the resident key. -/
theorem peek (g : Layout p q) (h : Prepared v 0 s i) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v i s none)) m (visit v 0 i).isSome (args v i s (key v i)) m := by
  obtain ⟨_,ran⟩ := Cursor.Peek.worker (pol:=pol) (m:=m) g.inner v 0 s h.bound
  apply Produces.returns
  let init := (Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)
  refine Produces.start g.body (n:=6) (s:=init) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine Records.unpack (g.body.site 1) [path v i s] rfl ?_
  refine At.call g.target (g.body.site 2) (·.set 4 (Cursor.output v 0 i)) ran rfl (restore_set rfl) ?_
  unfold Cursor.output key
  cases visit v 0 i with
  | none =>
    refine Records.pack (g.body.site 6) [path v i s] rfl ?_
    refine At.clear (g.body.site 9) 3 rfl ?_
    exact At.finish (g.body.site 7) (args v i s none) rfl ⟨rfl,rfl,rfl⟩
  | some j =>
    refine Records.pack (g.body.site 3) [path v i s] rfl ?_
    refine At.borrow (g.body.site 4) (v.key j) rfl ?_
    refine At.endLoans (g.body.site 8) rfl ?_
    exact At.finish (g.body.site 5) (args v i s (ref (v.key j))) rfl ⟨rfl,rfl,rfl⟩

end Key

end Side

end Algebra

end ViveProofs.Libraries.BTree
