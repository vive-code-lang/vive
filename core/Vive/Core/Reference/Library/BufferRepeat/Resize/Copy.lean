-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reserve

/-! Inspect the three selected callees and follow the length tests.
    Subtraction on the growth branch produces the exact missing count. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Machine
open Library.Compaction

def copyCode (reserve extend trim : String) : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .lt (.reg 3) (.reg 1)) 2 6,
   .step (.bin .sub 4 (.reg 1) (.reg 3)) 3 3,.step (.call reserve [] [0,4] []) 4 9,
   .step (.call extend [] [0,1,2] []) 5 9,.jump 8,.step (.cmp .lt (.reg 1) (.reg 3)) 7 8,
   .step (.call trim [] [0,1] []) 8 9,.ret true,.ret false]

structure Copies (p : Checked) (q : CheckedProc) (w : Bool) where
  reserve : Library.Worker p (Adapter.Implementation Reserve p)
  fill : Library.Worker p (fun q => PLift (Fill.Worker q w))
  trim : Library.Worker p (fun q => PLift (Truncate.Certificate q))
  body : Body q (copyCode reserve.name fill.name trim.name) 2

def Copies.read? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) : Option (Copies p q w) := do
  let reserve ← Library.Worker.find? p q 3 (provider? p)
  let fill ← Library.Worker.find? p q 4 (Fill.worker? w)
  let trim ← Library.Worker.find? p q 7 Truncate.read?
  let body ← body? q (copyCode reserve.name fill.name trim.name) 2
  return ⟨reserve,fill,trim,body.down⟩

def state (r : Request w) (args : Slots) (grown : Bool) :=
  (args.push (word r.live.size.toUInt64)).push (if grown then word (added r).toUInt64 else none)
def larger (r : Request w) := decide (r.live.size < r.stop.toNat)
def pc (r : Request w) : Nat := if larger r then 3 else if r.stop.toNat < r.live.size then 7 else 8

theorem Copies.start (c : Copies p q w) (r : Request w) :
    run p r.policy q r.mem (fuel+3) 0 (entrySlots q (input r)) =
      run p r.policy q r.mem fuel (pc r) (state r (input r) (larger r)) := by
  let f := ((input r).push none).push none
  let s := state r (input r) false
  have measured_ : runOp r.policy f r.mem (.len 3 0) = .ok ⟨true,s,r.mem⟩ := rfl
  have fit : r.live.size < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
  have lt : runOp r.policy s r.mem (.cmp .lt (.reg 3) (.reg 1)) = .ok ⟨larger r,s,r.mem⟩ := by
    rw [show larger r = decide (r.live.size.toUInt64 < r.stop) by
      simp [larger,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit]]; rfl
  rw [entry_vacant_locals c.body.vacant]
  change run p r.policy q r.mem (fuel+3) 0 f = _
  rw [step (c.body.site 0) measured_,if_pos rfl,step (c.body.site 1) lt]
  by_cases large : larger r
  · have sub : runOp r.policy s r.mem (.bin .sub 4 (.reg 1) (.reg 3)) = .ok ⟨true,state r (input r) true,r.mem⟩ := by
      have low : r.live.size.toUInt64 ≤ r.stop := by
        simpa [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' fit] using Nat.le_of_lt (of_decide_eq_true large)
      have diff : (added r).toUInt64 = r.stop - r.live.size.toUInt64 := by
        apply UInt64.toNat_inj.mp
        change (ask r).n.toNat = _
        rw [needed,UInt64.toNat_sub_of_le _ _ low,UInt64.toNat_ofNat_of_lt' fit];rfl
      simp only [state,↓reduceIte,diff];rfl
    rw [if_pos large,step (c.body.site 2) sub]
    simp [pc,large]
  · have lt' : runOp r.policy s r.mem (.cmp .lt (.reg 1) (.reg 3)) =
        .ok ⟨decide (r.stop.toNat < r.live.size),s,r.mem⟩ := by
      rw [show decide (r.stop.toNat < r.live.size) = decide (r.stop < r.live.size.toUInt64) by
        simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit]]; rfl
    rw [if_neg large,step (c.body.site 6) lt']
    simp [pc,large,s]

end Vive.Core.Reference.Library.BufferRepeat.Resize
