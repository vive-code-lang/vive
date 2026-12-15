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
  [.step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 1 1,
   .step (.pack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 2 2,
   .step (.borrow 2 0 ⟨false,[]⟩) 3 3,
   .step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 4 4,
   .step (.borrow 5 2 ⟨true,[2]⟩) 5 5,
   .step (.len 4 5) 6 6,
   .step (.drop 5) 12 12,
   .step (.bin .shr 3 (.reg 4) (.lit 1)) 8 8,
   .step (.set 6 (.lit 0)) 9 9,
   .step (.set 7 (.reg 3)) 10 10,
   .step (.pack 1 [8, 9, 10, 11, 3, 6, 7]) 11 11,
   .ret true,
   .step (.endLoans [2]) 7 7]

abbrev Layout (q : CheckedProc) := Body q code 14

def inspect (q : CheckedProc) : Option (PLift (Layout q)) := body? q code 14

def inputs (v : Arena) := #[some v.object,none]
def outputs (v : Arena) := #[none,some (value v (begin_ v) (whole v))]

theorem worker (body : Layout q) (v : Arena) (fit : v.links.size < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (inputs v)) m true (outputs v) m := by
  apply Produces.returns
  let init := Bank.empty.set 0 (some v.object)
  refine Produces.start body (n:=16) (s:=init) ?_ ?_
  · let header := match v.object with | .record vs => vs | _ => []
    refine Records.unpack (body.site 0) header rfl ?_
    refine Records.pack (body.site 1) header rfl ?_
    refine At.borrow (body.site 2) v.object rfl ?_
    refine Records.unpack (body.site 3) header rfl ?_
    refine At.borrow (body.site 4) (.owner v.links.id_ v.links.table) rfl ?_
    refine At.write (body.site 5) 4 v.links.size.toUInt64 rfl ?_
    refine Resident.dropRef (body.site 6) (.owner v.links.id_ v.links.table) rfl ?_
    refine At.clear (body.site 12) 2 rfl ?_
    refine At.bin (body.site 7) (show v.links.size.toUInt64 >>> 1 = (split v).toUInt64 from shifted fit 1 (by decide)) rfl ?_
    refine At.set (body.site 8) 0 rfl ?_
    refine At.set (body.site 9) (split v).toUInt64 rfl ?_
    refine Records.pack (body.site 10) (match value v (begin_ v) (whole v) with | .record vs => vs | _ => []) rfl ?_
    exact At.finish (body.site 11) (outputs v) rfl ⟨rfl,rfl,rfl⟩
  · apply initialSlots (n:=2) (inputs v) init rfl _ 14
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
