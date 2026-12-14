-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Model
import Vive.Core.Reference.Library.VectorDedup.Natural.Execution
import Vive.Core.Reference.Library.WordVector.Comparison

namespace Vive.Core.Reference.Library.WordVector.Dedup.Compact
open Machine

structure Certificate (p : Checked) (q : CheckedProc) where
  worker : VectorDedup.Natural.Certificate p q
  equal : Body worker.cmp.proc Comparison.equal.code 2

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let worker ← VectorDedup.Natural.read? p q
  let cmp ← body? worker.cmp.proc Comparison.equal.code 2
  return ⟨worker,cmp.down⟩

private theorem uniform (h : VectorDedup.Natural.Charges (α:=UInt64) (fun _ n => n = 4) xs n) :
    n = 4*xs.length := by
  induction h with
  | nil => rfl
  | cons one _ rest => simp only [List.length_cons]; omega

private theorem releases (xs : Words) (m : Memory) : VectorDedup.Natural.settle Value.word m xs = m := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simpa [VectorDedup.Natural.settle,Reference.release] using ih

private theorem array (v : Buffer) : VectorDedup.Natural.slots v.cap (v.items.toList.map Value.word) = args v := by
  rw [←Array.toList_map];rfl

def Certificate.cost (_ : Certificate p q) : Adapter.Cost := ⟨7,15⟩

theorem Certificate.compacts (c : Certificate p q) (r : Receiver) :
    Returns p r.policy (c.cost.bound r.vec.len) (frame q (args r.vec)) r.mem true
      (args (result r.vec)) r.mem := by
  let xs := r.vec.items.toList
  have fit : (xs.map Value.word).length < UInt64.size := by simp only [List.length_map];exact r.valid.length
  have cmp : VectorDedup.Natural.Reads c.worker.cmp r.policy Value.word (· == ·)
      (fun _ => True) (fun _ n => n = 4) := fun _ x y _ _ => ⟨4,Comparison.equal.compares c.equal x y 1,rfl⟩
  obtain ⟨ticks,walk,prices⟩ := cmp.walk r.mem (xs:=xs) (fun _ _ => True.intro)
  have used : ticks ≤ 4*xs.length := by
    rw [uniform prices,List.length_tail];omega
  rw [releases] at walk
  have ran := c.worker.executes r.vec.cap fit walk
  rw [←array r.vec,←array (result r.vec)]
  apply ran.extend
  simp only [List.length_map,Certificate.cost,Adapter.Cost.bound]
  change ticks+11*xs.length+7 ≤ 7+15*xs.length
  omega

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← certify? p q
  return ⟨c.cost,c.compacts⟩

end Vive.Core.Reference.Library.WordVector.Dedup.Compact
