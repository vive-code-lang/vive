-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Replace.Slot

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Replace

namespace Restore

def code : List Instr :=
  [.step (.unpack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 1 1,
   .step (.pack 4 [2, 3]) 2 2,
   .step (.sput 6 (.reg 1) 4) 3 5,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 4 4,
   .ret true,
   .step (.unpack 4 [2, 3]) 6 6,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 7 7,
   .ret false]

abbrev Layout (_p : Checked) (q : CheckedProc) := PLift (Body q code 9)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := body? q code 9

def args (v : Arena) (i : Nat) (val : Value) (ks := Keys.keep v.toStore i) := #[some (pending v i),reg (v.slot i),some (ks.key i),some val]
def result (v : Arena) (i : Nat) := #[some v.object,reg (v.slot i),none,none]

theorem fill (g : Layout p q) (u : Sparse) (v : Arena) (live : i < v.n)
    (at_ : v.slot i < u.cells.size) (nonempty : 0 < u.n) (key val : Value) :
    ∃ n, Returns p pol n (Machine.frame q #[some ((u.hole v i).map v),reg (v.slot i),some key,some val])
      m true #[some ((u.replace v i key val).map v),reg (v.slot i),none,none] m := by
  let dst := u.replace v i key val
  let b := (((Bank.empty.set 0 (some ((u.hole v i).map v))).set 1 (reg (v.slot i))).set 2 (some key)).set 3 (some val)
  apply Produces.returns
  refine Produces.start g.down (n:=13) (s:=b) ?_ rfl
  refine Records.unpack (g.down.site 0) ((u.hole v i).fields v) rfl ?_
  refine Records.pack (g.down.site 1) [key,val] rfl ?_
  refine Sparse.restore live at_ nonempty (g.down.site 2) rfl rfl rfl ?_
  refine Records.pack (g.down.site 3) (dst.fields v) rfl ?_
  exact At.finish (g.down.site 4) #[some (dst.map v),reg (v.slot i),none,none] rfl ⟨rfl,rfl,rfl⟩

theorem worker (g : Layout p q) (v : Arena) (live : i < v.n) (val : Value) (ks := Keys.keep v.toStore i) :
    ∃ n, Returns p pol n (Machine.frame q (args v i val ks)) m true (result (tree v i live val ks) i) m :=
  fill g (Sparse.init v) v live (v.inside live) (Nat.zero_lt_of_lt live) (ks.key i) val

end Restore

end Replace

end Entry

end ViveProofs.Libraries.BTree
