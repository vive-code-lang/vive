-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Tracks
import ViveProofs.Libraries.BTree.Length.Reader
import ViveProofs.Libraries.BTree.Traversal.Bank
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Open

def code : List Instr :=
  [.step (.borrow 4 0 ⟨false,[2]⟩) 1 1,
   .step (.len 3 4) 2 2,
   .step (.drop 4) 3 3,
   .step (.bin .shr 2 (.reg 3) (.lit 1)) 4 4,
   .step (.unpack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 5 5,
   .step (.set 13 (.lit 0)) 6 6,
   .step (.set 14 (.reg 2)) 7 7,
   .step (.pack 1 [5, 6, 7, 8, 2, 13, 14]) 8 8,
   .ret true]

abbrev Layout (q : CheckedProc) := Body q code 13

def inspect (q : CheckedProc) : Option (PLift (Layout q)) := body? q code 13

def inputs (v : Arena) := #[some v.object,none]
def outputs (v : Arena) := #[none,some (value v (begin_ v) (whole v))]

theorem worker (body : Layout q) (v : Arena) (fit : v.links.size < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (inputs v)) m true (outputs v) m := by
  apply Produces.returns
  let init := Bank.empty.set 0 (some v.object)
  refine Produces.start body (n:=15) (s:=init) ?_ ?_
  · refine At.borrow (body.site 0) (.owner v.links.id_ v.links.table) rfl ?_
    refine At.write (body.site 1) 3 v.links.size.toUInt64 rfl ?_
    refine Resident.dropRef (body.site 2) (.owner v.links.id_ v.links.table) rfl ?_
    refine At.bin (body.site 3) (show v.links.size.toUInt64 >>> 1 = (split v).toUInt64 from shifted fit 1 (by decide)) rfl ?_
    refine Records.unpack (body.site 4) (match v.object with | .record vs => vs | _ => []) rfl ?_
    refine At.set (body.site 5) 0 rfl ?_
    refine At.set (body.site 6) (split v).toUInt64 rfl ?_
    refine Records.pack (body.site 7) (match value v (begin_ v) (whole v) with | .record vs => vs | _ => []) rfl ?_
    exact At.finish (body.site 8) (outputs v) rfl ⟨rfl,rfl,rfl⟩
  · apply initialSlots (n:=2) (inputs v) init rfl _ 13
    intro i h; simp [init,Bank.set,Bank.empty,show 0 ≠ i by omega]

end Open

theorem length (body : Body q Length.code 1) (v : Arena) (s : Cursor) (x : Interval) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[ref (value v s x),none]) m true
      #[ref (value v s x),reg x.length] m := by
  apply Produces.returns
  refine Produces.start body (n:=3) (s:=Bank.empty.set 0 (ref (value v s x))) ?_ rfl
  refine At.borrow (body.site 0) (.indexed x.length s.cells) rfl ?_
  refine At.write (body.site 1) 1 x.length.toUInt64 rfl ?_
  refine Resident.dropRef (body.site 2) (.indexed x.length s.cells) rfl ?_
  exact At.finish (body.site 3) #[ref (value v s x),reg x.length] rfl ⟨rfl,rfl,rfl⟩

end Into

end ViveProofs.Libraries.BTree
