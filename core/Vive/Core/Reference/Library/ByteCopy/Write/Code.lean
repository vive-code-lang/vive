-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Write.Model
import Vive.Core.Reference.Library.ByteCopy.Transfer.Reader
import Vive.Core.Reference.Library.ByteCopy.Append.Reader

/-! A write crosses the initialized end only after the capacity
    preflight. In place, the copy receives a narrowed byte loan. -/
namespace Vive.Core.Reference.Library.ByteCopy.Write
open Machine

def window : CallWindow := ⟨1,.reg 1,.reg 7,1⟩
def code (prepare append copy : String) : List Instr :=
  [.step (.len 4 2) 1 1,.step (.bin .add 5 (.reg 1) (.reg 4)) 2 2,
   .step (.cmp .le (.reg 1) (.reg 5)) 3 13,.step (.set 3 (.reg 5)) 4 4,
   .step (.len 6 0) 5 5,.step (.cmp .lt (.reg 6) (.reg 5)) 6 9,
   .step (.call prepare [] [0,1,3] []) 7 13,.step (.call append [] [0,2] []) 8 13,.jump 12,
   .step (.len 7 2) 10 10,.step (.lend 9 0 (.buffer (.scalar .octet)) .octet) 11 11,
   .step (.call copy [] [2,9,8] [window]) 15 17,.ret true,.ret false,
   .step (.endLoans [9]) 12 12,.step (.restore 0 9 (.buffer (.scalar .octet)) .octet true) 14 14,
   .step (.endLoans [9]) 13 13,.step (.restore 0 9 (.buffer (.scalar .octet)) .octet true) 16 16]

structure Writes (p : Checked) (q : CheckedProc) where
  prepare : Worker p (Collection.Dense.Batch.Prepare.Prepares p)
  append : Worker p (fun q => PLift (Append.Shape q true))
  copy : Worker p (Transfer.Copies p)
  body : Body q (code prepare.name append.name copy.name) 7

def slots (r : Request) (xs : Array Value) (stop n end_ len width count loan : Option Value) :=
  r.args xs ++ #[stop,n,end_,len,width,count,loan]
def measured (r : Request) :=
  slots r r.live none (word r.width.toUInt64) (word r.stop.toUInt64) none none none none
def work (r : Request) (xs : Array Value) (width count loan : Option Value := none) :=
  slots r xs (word r.stop.toUInt64) (word r.width.toUInt64) (word r.stop.toUInt64)
    (word r.size.toUInt64) width count loan

theorem Writes.start (h : Writes p q) (r : Request) :
    run p r.policy q r.mem (fuel+3) 0 (entrySlots q (r.args r.live)) =
      run p r.policy q r.mem fuel (if r.stop<2^64 then 3 else 13) (measured r) := by
  let f := slots r r.live none none none none none none none
  let s := slots r r.live none (word r.width.toUInt64) none none none none none
  have n : runOp r.policy f r.mem (.len 4 2) = .ok ⟨true,s,r.mem⟩ := rfl
  have add : runOp r.policy s r.mem (.bin .add 5 (.reg 1) (.reg 4)) = .ok ⟨true,measured r,r.mem⟩ := by
    rw [measured,show r.stop.toUInt64 = r.first + r.width.toUInt64 by simp [Request.stop,Request.start]]
    rfl
  have test : runOp r.policy (measured r) r.mem (.cmp .le (.reg 1) (.reg 5)) =
      .ok ⟨decide (r.stop < 2^64),measured r,r.mem⟩ := by
    have fit : IR.Cmp.le.eval r.first r.stop.toUInt64 = decide (r.stop<2^64) := by
      simpa only [Request.stop,Request.start,show r.first.toNat.toUInt64=r.first from UInt64.ofNat_toNat]
        using addition_fits r.first.toNat_lt r.sized
    rw [←fit]; rfl
  rw [entry_vacant_locals h.body.vacant]
  change run _ _ _ _ _ _ f = _
  rw [step (h.body.site 0) n,if_pos rfl,step (h.body.site 1) add,if_pos rfl,step (h.body.site 2) test]
  simp

theorem Writes.select (h : Writes p q) (r : Request) (fit : r.stop<2^64) :
    run p r.policy q r.mem (fuel+3) 3 (measured r) =
      run p r.policy q r.mem fuel (if r.size < r.stop then 6 else 9) (work r r.live) := by
  let s := slots r r.live (word r.stop.toUInt64) (word r.width.toUInt64) (word r.stop.toUInt64) none none none none
  let t := work r r.live
  have stop : runOp r.policy (measured r) r.mem (.set 3 (.reg 5)) = .ok ⟨true,s,r.mem⟩ := rfl
  have old : runOp r.policy s r.mem (.len 6 0) = .ok ⟨true,t,r.mem⟩ := by
    unfold t work;rw [←r.extent]; rfl
  have test : runOp r.policy t r.mem (.cmp .lt (.reg 6) (.reg 5)) =
      .ok ⟨decide (r.size < r.stop),t,r.mem⟩ := by
    rw [←cmp_lt (show r.size<2^64 from Nat.lt_of_le_of_lt r.valid r.fit) fit]; rfl
  rw [step (h.body.site 3) stop,if_pos rfl,step (h.body.site 4) old,if_pos rfl,step (h.body.site 5) test]
  simp [t]
end Vive.Core.Reference.Library.ByteCopy.Write
