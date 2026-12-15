-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.BTree.Range.Step
import ViveProofs.Libraries.IndexedSort.Delegate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Reader

def code (b : Bool) (shift : String) : List Instr :=
  [.step (.set 15 (.lit (dir b))) 1 1,
   .step (.unpack 0 [3, 4, 5]) 2 2,
   .step (.unpack 4 [11, 12, 13, 14]) 3 3,
   .step (.unpack 3 [16, 17, 18, 19, 20, 21, 22, 23]) 4 4,
   .step (.select .eq 6 (.lit (dir b)) (.lit 0) (.reg 13) (.reg 14)) 5 5,
   .step (.cmp .le (.lit 1) (.reg 6)) 6 18,
   .step (.bin .sub 7 (.reg 6) (.lit 1)) 7 7,
   .step (.pack 3 [16, 17, 18, 19, 20, 21, 22, 23]) 8 8,
   .step (.borrow 8 3 ⟨false,[]⟩) 9 9,
   .step (.unpack 3 [16, 17, 18, 19, 20, 21, 22, 23]) 10 10,
   .step (.call shift [] [8, 11, 12, 13, 14, 15] []) 22 22,
   .step (.stake 17 (.reg 7) 9) 12 18,
   .step (.unpack 9 [10, 2]) 13 13,
   .step (.bin .sub 5 (.reg 5) (.lit 1)) 14 14,
   .step (.pack 4 [11, 12, 13, 14]) 15 15,
   .step (.pack 3 [16, 17, 18, 19, 20, 21, 22, 23]) 16 16,
   .step (.pack 1 [3, 4, 5, 7, 10]) 17 17,
   .ret true,
   .step (.pack 4 [11, 12, 13, 14]) 19 19,
   .step (.pack 3 [16, 17, 18, 19, 20, 21, 22, 23]) 20 20,
   .step (.pack 0 [3, 4, 5]) 21 21,
   .ret false,
   .step (.endLoans [8]) 11 11]

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) := Delegate p q (code b) 21 (Shift.Layout p)
def inspect (p : Checked) (q : CheckedProc) (b : Bool) := delegate p q 10 (code b) 21 (Shift.inspect p)

private def slots (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  (((u.set 11 (some s.front.value)).set 12 (some s.back.value)).set 13 (reg (Range.ticket v x false))).set 14 (reg (Range.ticket v x true))

/-- Subtracting one from the selected handle refuses exactly on an empty interval. -/
theorem worker (g : Layout p q b) (outside : Nat) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args outside v x s)) m (useful x)
      (nextOut outside v x s b out) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  let a := Bank.empty.set 0 (some (iterator outside v x s))
  let P : Post := fun yes vals mem => ∃ t, yes=useful x ∧ vals=nextOut outside v x s b t ∧ mem=m ∧
    Ready v (x.next b) t ∧ Shift.Update s t x b
  have proof : Produces p pol (Machine.frame q (args outside v x s)) m P := by
    have init : args outside v x s ++ Array.replicate 21 none = packed 24 a := by
      refine Traversal.initialSlots (n:=3) (args outside v x s) a rfl ?_ 21
      intro j h
      simp [a,Bank.set,Bank.empty,show 0≠j by omega]
    refine Produces.start g.body (n:=24) (s:=a) ?_ init
    refine At.set (g.body.site 0) (dir b) rfl ?_
    refine Records.unpack (g.body.site 1) (fields outside v.object v x s) rfl ?_
    refine Records.unpack (g.body.site 2) (pathFields v x s) rfl ?_
    refine Records.unpack (g.body.site 3) (Replace.original v) rfl ?_
    refine At.write (g.body.site 4) 6 (Range.ticket v x b).toUInt64 (by cases b <;> rfl) ?_
    refine Resident.testLE (g.body.site 5) (i:=1) (by decide) (ticket_fits ok.upper b) rfl rfl ?_ ?_
    · intro pos
      have h : x.live := by
        by_cases live : x.live
        · exact live
        · simp [Range.ticket,Interval.pick,live] at pos
      let y := x.next b
      let i := x.rank b
      have loc : (Range.ticket v x b).toUInt64 - 1 = (v.slot i).toUInt64 := by
        rw [ticket_eq h]
        exact IndexedSort.dec _
      have len : x.length+outside = (y.length+outside)+1 := by
        rw [Interval.length_next]
        unfold Interval.length Interval.live at *
        omega
      have num : (x.length+outside).toUInt64 - 1 = (y.length+outside).toUInt64 := by rw [len,IndexedSort.dec]
      obtain ⟨_,out,ran,held,shift⟩ := Shift.worker (m:=m) (pol:=pol) g.inner ok h b
      refine At.bin (g.body.site 6) loc rfl ?_
      refine Records.pack (g.body.site 7) (Replace.original v) rfl ?_
      refine At.borrow (g.body.site 8) v.object rfl ?_
      refine Records.unpack (g.body.site 9) (Replace.original v) rfl ?_
      refine At.call g.target (g.body.site 10) (slots v y out) ran rfl (restore_four rfl) ?_
      refine At.clear (g.body.site 22) 8 rfl ?_
      refine Replace.take v (inside (back:=b) ok.upper h) (g.body.site 11) rfl rfl ?_
      refine Records.unpack (g.body.site 12) [v.key i,v.value i] rfl ?_
      refine At.bin (g.body.site 13) num rfl ?_
      refine Records.pack (g.body.site 14) (pathFields v y out) rfl ?_
      refine Records.pack (g.body.site 15) (Replace.fields v (Replace.hole v i)) rfl ?_
      refine Records.pack (g.body.site 16) (ticketFields outside v y out i) rfl ?_
      refine At.finish (g.body.site 17) #[none,some (ticketOf outside v y out i),some (v.value i)] rfl ?_
      exact ⟨out,by simp [useful,h],by simp [nextOut,h,i,y],rfl,held,shift⟩
    · intro zero
      have h : ¬x.live := by
        intro live
        rw [ticket_eq live] at zero
        simp [handle] at zero
      refine Records.pack (g.body.site 18) (pathFields v x s) rfl ?_
      refine Records.pack (g.body.site 19) (Replace.original v) rfl ?_
      refine Records.pack (g.body.site 20) (fields outside v.object v x s) rfl ?_
      refine At.finish (g.body.site 21) (args outside v x s) rfl ?_
      exact ⟨s,by simp [useful,h],by simp [args,nextOut,h],rfl,by simpa [Interval.next,h] using ok,.unchanged s⟩
  obtain ⟨cost,_,_,_,done,t,rfl,rfl,rfl,held,shift⟩ := proof
  exact ⟨cost,t,done,held,shift⟩

end Reader

end Mutable

end ViveProofs.Libraries.BTree
