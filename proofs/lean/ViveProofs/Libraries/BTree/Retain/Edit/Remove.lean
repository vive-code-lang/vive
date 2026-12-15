-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Edit.Next
import ViveProofs.Libraries.BTree.Projection.Field

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Edit

open Traversal

namespace Key

abbrev code := Field.code [4]
abbrev Layout (q : CheckedProc) := PLift (Body q code 0)

theorem worker (g : Layout q) (u : State) (v : Arena) (s : Tape) (i : Nat) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (ticket u v s i),none]) m true
      #[ref (ticket u v s i),ref (v.key i)] m :=
  Field.worker g (ticket u v s i) (v.key i) rfl

end Key

namespace Remove

def code : List Instr :=
  [.step (.unpack 0 [3,4,5,6,1]) 1 1,
   .step (.unpack 3 [7,8,9,10]) 2 2,
   .step (.unpack 7 [11,12,13,14,15,16,17,18]) 3 3,
   .step (.store 13 (.reg 6) (.reg 18)) 4 10,
   .step (.bin .add 18 (.reg 6) (.lit 1)) 5 5,
   .step (.set 5 (.lit 1)) 6 6,
   .step (.pack 7 [11,12,13,14,15,16,17,18]) 7 7,
   .step (.pack 3 [7,8,9,10]) 8 8,
   .step (.pack 2 [3,4,5]) 9 9,.ret true,
   .step (.pack 7 [11,12,13,14,15,16,17,18]) 11 11,
   .step (.pack 3 [7,8,9,10]) 12 12,
   .step (.pack 0 [3,4,5,6,1]) 13 13,.ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 16)
def inspect (q : CheckedProc) := body? q code 16

theorem worker {u : State} {v : Arena} (g : Layout q) (s : Tape) (live : i < v.n) (room : v.slot i < u.links.size) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (ticket u v s i),none,none]) m true
      #[none,some (v.key i),some ((u.take v i).image v s)] m := by
  let w := u.take v i
  apply Produces.returns
  refine Produces.start g.down (n:=19) (s:=Bank.empty.set 0 (some (ticket u v s i))) ?_
    (onlyInput (n:=3) (by decide) rfl 16)
  refine Records.unpack (g.down.site 0) (parts u v s i) rfl ?_
  refine Records.unpack (g.down.site 1) (Mutable.Cursor.fields ((u.hole v i).map v) 0 s) rfl ?_
  refine Records.unpack (g.down.site 2) ((u.hole v i).fields v) rfl ?_
  refine Resident.Stable.Indices.store (j:=u.free.toNat) (g.down.site 3) u.links rfl rfl
    (by rw [show u.free.toNat.toUInt64 = u.free from UInt64.ofNat_toNat]; rfl) room (v.slot_fit live) ?_
  refine At.bin (g.down.site 4) (inc (v.slot i)) rfl ?_
  refine At.write (g.down.site 5) 5 1 rfl ?_
  refine Records.pack (g.down.site 6) (w.fields v) rfl ?_
  refine Records.pack (g.down.site 7) (Mutable.Cursor.fields (w.map v) 0 s) rfl ?_
  refine Records.pack (g.down.site 8) (w.parts v s) rfl ?_
  exact At.finish (g.down.site 9) #[none,some (v.key i),some (w.image v s)] rfl ⟨rfl,rfl,rfl⟩

end Remove

end Retain.Edit

end ViveProofs.Libraries.BTree
