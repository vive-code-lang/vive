-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Tracks
import ViveProofs.Libraries.BTree.Length.Reader
import ViveProofs.Libraries.BTree.Traversal.Bank
import ViveProofs.Libraries.BTree.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Open

def code : List Instr :=
  [.step (.unpack 0 [2, 4, 3, 5, 6, 7, 8, 9]) 1 1,
   .step (.len 11 3) 2 2,
   .step (.bin .shr 10 (.reg 11) (.lit 1)) 3 3,
   .step (.set 12 (.lit 0)) 4 4,
   .step (.set 13 (.reg 10)) 5 5,
   .step (.pack 1 [2, 4, 3, 5, 10, 12, 13]) 6 6,
   .ret true]

def inputs (v : Arena) := #[some v.object,none]
def outputs (v : Arena) := #[none,some (value v (begin_ v) (whole v))]

def locals (v : Arena) :=
  let first := ((Bank.empty.set 2 (some v.table)).set 4 (some v.entries)).set 3 v.links.slot
  ((((first.set 5 (reg v.root)).put 6 v.topNode).put 7 v.freeNode).put 8 v.top).put 9 v.free

def final_ (v : Arena) :=
  let init := (Bank.empty.set 1 (some (value v (begin_ v) (whole v)))).set 11 (reg v.links.size)
  (((init.put 6 v.topNode).put 7 v.freeNode).put 8 v.top).put 9 v.free

theorem worker (body : Body q code 12) (v : Arena) (fit : v.links.size < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (inputs v)) m true (outputs v) m := by
  apply StructuralKeys.Owned.returns
  let init := Bank.empty.set 0 (some v.object)
  refine Produces.start body (n:=14) (s:=init) ?_ ?_
  · refine Records.unpack (body.site 0) (match v.object with | .record vs => vs | _ => []) rfl ?_
    refine At.write (body.site 1) 11 v.links.size.toUInt64 rfl ?_
    refine At.compute (body.site 2) 10 (show v.links.size.toUInt64 >>> 1 = (split v).toUInt64 from shifted fit 1 (by decide)) rfl ?_
    refine At.write (body.site 3) 12 0 rfl ?_
    refine At.write (body.site 4) 13 (split v).toUInt64 rfl ?_
    refine Records.pack (body.site 5) (match value v (begin_ v) (whole v) with | .record vs => vs | _ => []) rfl ?_
    exact At.finish (body.site 6) (outputs v) rfl ⟨rfl,rfl,rfl⟩
  · apply initialSlots (n:=2) (inputs v) init rfl _ 12
    intro i h; simp [init,Bank.set,Bank.empty,show 0 ≠ i by omega]

end Open

theorem length (body : Body q Length.code 1) (v : Arena) (s : Cursor) (x : Interval) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[ref (value v s x),none]) m true
      #[ref (value v s x),reg x.length] m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n:=3) (s:=Bank.empty.set 0 (ref (value v s x))) ?_ rfl
  refine At.borrow (body.site 0) (.indexed x.length s.cells) rfl ?_
  refine At.write (body.site 1) 1 x.length.toUInt64 rfl ?_
  refine Resident.dropRef (body.site 2) (.indexed x.length s.cells) rfl ?_
  exact At.finish (body.site 3) #[ref (value v s x),reg x.length] rfl ⟨rfl,rfl,rfl⟩

end Into

end ViveProofs.Libraries.BTree
