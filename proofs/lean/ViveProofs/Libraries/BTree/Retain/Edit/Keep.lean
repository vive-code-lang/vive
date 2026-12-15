-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Edit.Next
import ViveProofs.Libraries.BTree.Entry.Replace.Restore

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Edit.Keep

open Traversal Entry.Replace

def code (restore : String) : List Instr :=
  [.step (.unpack 0 [3,4,5,6,7]) 1 1,
   .step (.unpack 3 [8,9,10,11]) 2 2,
   .step (.unpack 8 [12,13,14,15,16,17,18,19]) 3 3,
   .step (.store 14 (.reg 6) (.reg 4)) 4 13,
   .step (.pack 8 [12,13,14,15,16,17,18,19]) 5 5,
   .step (.call restore [] [8,6,7,1] []) 6 7,
   .step (.unpack 8 [12,13,14,15,16,17,18,19]) 8 8,
   .step (.unpack 8 [12,13,14,15,16,17,18,19]) 13 13,
   .step (.bin .add 4 (.reg 6) (.lit 1)) 9 9,
   .step (.pack 8 [12,13,14,15,16,17,18,19]) 10 10,
   .step (.pack 3 [8,9,10,11]) 11 11,
   .step (.pack 2 [3,4,5]) 12 12,.ret true,
   .step (.pack 8 [12,13,14,15,16,17,18,19]) 14 14,
   .step (.pack 3 [8,9,10,11]) 15 15,
   .step (.pack 0 [3,4,5,6,7]) 16 16,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 17 (Restore.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 5 code 17 (Restore.inspect p)

theorem worker (g : Layout p q) (s : Tape) (h : Prefix v f i u) (live : i < v.n)
    (space : v.cells.size ≤ v.links.size) (val : Value) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (ticket u v s i),some val,none]) m true
      #[none,none,some ((u.save v i val).image v s)] m := by
  let link := (u.keep v i).toSparse
  let out := u.save v i val
  have low : v.slot i < link.cells.size := h.width.symm ▸ v.inside live
  have positive : 0 < link.n := by change 0 < u.n; rw [h.count]; omega
  obtain ⟨_,ran⟩ := Restore.fill (pol:=pol) (m:=m) g.inner link v live low positive (v.key i) val
  let bank := (Bank.empty.set 0 (some (ticket u v s i))).set 1 (some val)
  apply Produces.returns
  have init : #[some (ticket u v s i),some val,none] ++ Array.replicate 17 none = packed 20 bank := by
    refine initialSlots (n:=3) _ bank rfl ?_ 17
    intro j later
    simp [bank,Bank.empty,Bank.set,show 0≠j by omega,show 1≠j by omega]
  refine Produces.start g.body (n:=20) (s:=bank) ?_ init
  refine Records.unpack (g.body.site 0) (parts u v s i) rfl ?_
  refine Records.unpack (g.body.site 1) (Mutable.Cursor.fields ((u.hole v i).map v) 0 s) rfl ?_
  refine Records.unpack (g.body.site 2) ((u.hole v i).fields v) rfl ?_
  refine Resident.Stable.Indices.store (j:=u.head.toNat) (g.body.site 3) u.links rfl rfl
    (by rw [show u.head.toNat.toUInt64 = u.head from UInt64.ofNat_toNat]; rfl) (h.room space live) (v.slot_fit live) ?_
  refine Records.pack (g.body.site 4) ((link.hole v i).fields v) rfl ?_
  refine At.call g.target (g.body.site 5) (fun b => ((b.set 8 (some (out.map v))).set 7 none).set 1 none)
    ran rfl (Resident.restore_three rfl) ?_
  refine Records.unpack (g.body.site 6) (out.fields v) rfl ?_
  refine At.bin (g.body.site 8) (inc (v.slot i)) rfl ?_
  refine Records.pack (g.body.site 9) (out.fields v) rfl ?_
  refine Records.pack (g.body.site 10) (Mutable.Cursor.fields (out.map v) 0 s) rfl ?_
  refine Records.pack (g.body.site 11) (out.parts v s) rfl ?_
  exact At.finish (g.body.site 12) #[none,none,some (out.image v s)] rfl ⟨rfl,rfl,rfl⟩

end Retain.Edit.Keep

end ViveProofs.Libraries.BTree
