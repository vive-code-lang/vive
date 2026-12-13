-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Model

/-! An exact grow requests just the missing capacity. The checked
    fill callee copies the seed into the remaining suffix. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Machine
open Library.Compaction

def growthCode (fill : String) : List Instr :=
  [.step (.reserve 0 (.reg 1)) 1 3,.step (.call fill [] [0,1,2] []) 2 3,.ret true,.ret false]

structure Grows (p : Checked) (q : CheckedProc) (w : Bool) where
  fill : Library.Worker p (fun q => PLift (Fill.Worker q w))
  body : Body q (growthCode fill.name) 0

def Grows.read? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) : Option (Grows p q w) := do
  let fill ← Library.Worker.find? p q 1 (Fill.worker? w)
  let body ← body? q (growthCode fill.name) 0
  return ⟨fill,body.down⟩

private theorem reserve (r : Request w) (reply : ticket true r=(ok,after)) :
    runOp r.policy (input r) r.mem (.reserve 0 (.reg 1)) =
      .ok ⟨ok,if ok then args r (capacity true r) r.live else input r,after⟩ := by
  have vec : liveAt (input r) 0=.ok (.buffer r.cap r.live) := rfl
  have stop : readArg (input r) (.reg 1)=.ok r.stop := rfl
  by_cases fit : r.stop.toNat ≤ r.cap
  · simp [ticket,capacity,fit,Reference.request] at reply
    obtain ⟨rfl,rfl⟩ := reply
    simp [runOp,vec,stop,fit,Value.growth,bind,pure,Except.bind,Except.pure,capacity]
    rfl
  · have large : capacity true r=r.stop.toNat := by simp [capacity,fit,Collection.Capacity.expand]
    rw [ticket,large] at reply
    simp only [runOp,vec,stop,fit,Value.growth,bind,pure,Except.bind,Except.pure,large,
      ↓reduceIte,reply]
    cases ok <;> rfl
theorem Grows.executes (c : Grows p q w) (r : Request w) :
    (grow true r).runs p q (8+5*(grow true r).units) := by
  unfold grow
  generalize reply : ticket true r = award
  obtain ⟨ok,after⟩ := award
  have acquired := reserve r reply
  cases ok <;> simp only [Bool.false_eq_true,↓reduceIte,Adapter.Call.runs] at acquired ⊢ <;>
    rw [frame,entry_vacant_locals c.body.vacant]
  · exact ⟨input r,(step (c.body.site 0) acquired).trans (ret (c.body.site 3)),rfl⟩
  · let cap := capacity true r
    let start := args r cap r.live
    let out := args r cap (extended r)
    obtain ⟨kept,room,fit⟩ := bounds true r
    have filled : Returns p r.policy (5*added r+5) (frame c.fill.proc start) after true out after :=
      Fill.Worker.fills c.fill.cert.down r.seed fit (Nat.le_trans r.valid kept) room
    have tail : Returns p r.policy 1 ⟨q,2,out⟩ after true out after := ⟨out,ret (c.body.site 2),rfl⟩
    have site : q.code[1]?=some (.step (.call c.fill.name [] [0,1,2] []) 2 3) := c.body.site 1
    have pass : ([0,1,2].map fun i => start[i]!).toArray=start := rfl
    have done := c.fill.call site pass filled (by change 3≤3; decide) rfl tail
    exact (done.before (step (c.body.site 0) acquired)).extend (by omega)

def grow? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (grow (w:=w) true) p q) := do
  let c ← Grows.read? w p q
  return ⟨⟨8,5⟩,c.executes⟩

end Vive.Core.Reference.Library.BufferRepeat.Resize
